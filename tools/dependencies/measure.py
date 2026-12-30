"""Measure transitive Lean declaration costs and reject undeclared axioms."""

import argparse
import contextlib
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT))
import verify


def graph_from_lines(raw):
    graph = {}
    for line in raw.splitlines():
        row = json.loads(line)
        if row["name"] in graph:
            raise ValueError(f"Ambiguous printed declaration name {row['name']}")
        graph[row["name"]] = row
    return graph


def local_modules(work, lean, modules):
    """Read a closed list of compiled modules, leaving imports outside its boundary."""
    names = tuple(modules)
    if not names:
        return {}
    # Inspect each .olean independently in one Lean process. graph_from_lines
    # rejects ambiguous declaration names, including across module boundaries.
    return graph_from_lines(verify.run([lean, "-j1", "--run", HERE / "Closure.lean",
                                        work, names[0], "--local", *names[1:]]))


def follow_local(graph, root, *, full=False):
    """Follow value references, optionally including type and structural references."""
    reached, pending = set(), [root]
    if root not in graph:
        raise ValueError(f"Missing local root {root}")
    while pending:
        name = pending.pop()
        if name in reached or name not in graph:
            continue
        reached.add(name)
        row = graph[name]
        if row["kind"] == "axiom":
            raise ValueError(f"Unexpected local axiom {name}")
        pending.extend(row["body_refs"])
        if full:
            pending.extend(row["type_refs"] + row["structure_refs"])
    return reached


def compile_graph(source, roots, mathlib=False, *, local=False, required_reports=()):
    """Read the compiled graph. In local mode imported edges are left unresolved."""
    with contextlib.redirect_stdout(sys.stderr):
        lean, _ = verify.lean_toolchain()
    tools = Path(verify.run([lean, "--print-prefix"]).strip()) / "bin"
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    work = ROOT
    command = [tools / "lean"]
    if mathlib:
        work = ROOT / ".out/upstream/mathlib4"
        pin = (ROOT / "mathlib-revision").read_text().strip()
        if verify.run(["git", "rev-parse", "HEAD"], cwd=work).strip() != pin:
            raise RuntimeError("Expected the pinned Mathlib checkout")
        command = [tools / "lake", "env", *command]
    output = ROOT / ".out"
    output.mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=output) as temp:
        directory = Path(temp)
        path = directory / "Measured.lean"
        path.write_bytes(source)
        logs = verify.run([*command, "-R", directory, "-o", path.with_suffix(".olean"), path],
                          cwd=work, env=env)
        if logs:
            print(logs, end="", file=sys.stderr)
        missing = set(required_reports) - set(logs.splitlines())
        if missing:
            raise ValueError(f"Missing compiler reports: {sorted(missing)}")
        walker = [tools / "lean", "--run", HERE / "Closure.lean"]
        if local:
            roots = ["--local"]
        elif mathlib:
            # Full Mathlib closures visit millions of expressions. Compile only
            # the walker, never the measured proof, to native code. Rebuild from
            # the reviewed source each run and discard it with the temporary tree.
            if (tools / "leanc").is_file():
                c_file = directory / "Closure.c"
                binary = directory / "closure"
                verify.run([tools / "lean", "-R", HERE, "-c", c_file, HERE / "Closure.lean"],
                           cwd=ROOT, env=env)
                verify.run([tools / "leanc", "-O2", "-o", binary, c_file], cwd=directory, env=env)
                walker = [binary]
            walker = [tools / "lake", "env", *walker]
        raw = verify.run([*walker, directory, "Measured", *roots], cwd=work, env=env)
        return graph_from_lines(raw)


def reachable(graph, roots):
    pending = list(roots)
    found = set()
    while pending:
        name = pending.pop()
        if name in found:
            continue
        if name not in graph:
            raise ValueError(f"Incomplete dependency graph, missing {name}")
        found.add(name)
        for field in ("type_refs", "body_refs", "structure_refs"):
            pending.extend(graph[name][field])
    return found


def count(graph, names):
    return {
        "declarations": len(names),
        "type_nodes": sum(graph[name]["type_nodes"] for name in names),
        "body_nodes": sum(graph[name]["body_nodes"] for name in names),
    }


def summarize(graph, root, allowed=()):
    names = reachable(graph, [root])
    module = graph[root]["module"]
    local = {name for name in names if graph[name]["module"] == module}
    axioms = {name for name in names if graph[name]["kind"] == "axiom"}
    refused = axioms.difference(allowed) | ({"sorryAx"} & names)
    return {
        "root": root,
        "module": module,
        "root_only": count(graph, {root}),
        "same_module": count(graph, local),
        "full": count(graph, names),
        "axioms": sorted(axioms),
        "refused": sorted(refused),
    }


def measure(source, roots, *, mathlib=False, allowed=(), include_graph=False):
    graph = compile_graph(source, roots, mathlib)
    report = {
        "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip() if mathlib else None,
        "source_sha256": hashlib.sha256(source).hexdigest(),
        "roots": [summarize(graph, root, allowed) for root in roots],
        "union": count(graph, reachable(graph, roots)),
    }
    if include_graph:
        report["graph"] = graph
    return report


def emit(report):
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    return int(any(row["refused"] for row in report["roots"]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("roots", nargs="+")
    parser.add_argument("--mathlib", action="store_true")
    parser.add_argument("--allow-axiom", action="append", default=[])
    parser.add_argument("--graph", action="store_true")
    args = parser.parse_args()
    try:
        sys.exit(emit(measure(args.source.read_bytes(), args.roots, mathlib=args.mathlib,
                              allowed=args.allow_axiom, include_graph=args.graph)))
    except (ValueError, RuntimeError, OSError, subprocess.SubprocessError) as exc:
        sys.exit(str(exc))
