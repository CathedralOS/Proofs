"""Measure local Lean source import reachability without building DifferentialGeometry."""
import argparse
import json
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
CACHE = ROOT / ".out" / "upstream"
REPORT = ROOT / ".out" / "poincare" / "imports.json"
UPSTREAM = "qinz1yang/differential-geometry"
ADAPTER = "liao9yuan/differential-geometry-mathdb"
REVISIONS = {
    UPSTREAM: "7a48598d35109aa99d1cc678e2724c213cdf4ff3",
    ADAPTER: "9f65eaf95b9ff5f1b39cfb2d2d24e51aed891568",
}
MATHLIB = "0df444a360eaa60ab8c11dca51a86af692955474"
SMOOTH = "DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Skeleton.PoincareEndgame"
TOPOLOGICAL = "DifferentialGeometry.Topology.ThreeManifold.Poincare"
FROZEN = "FtpEvalBench.YPoincare_poincare_conjecture"


def git(path, *args):
    return subprocess.check_output(["git", *args], cwd=path, text=True).strip()


def checkout(repo, revision, fetch, *, path=None, mathlib=MATHLIB, toolchain="leanprover/lean4:v4.33.1"):
    path = path or CACHE / repo.split("/")[1]
    if not path.exists():
        if not fetch:
            raise RuntimeError(f"Missing {path}. Use --fetch to obtain both sources.")
        path.mkdir(parents=True)
        git(path, "init", "--quiet")
        git(path, "remote", "add", "origin", f"https://github.com/{repo}.git")
        git(path, "fetch", "--quiet", "--depth=1", "origin", revision)
        git(path, "checkout", "--quiet", "--detach", revision)
    if (Path(git(path, "rev-parse", "--show-toplevel")).resolve() != path.resolve()
            or git(path, "rev-parse", "HEAD") != revision or git(path, "status", "--porcelain")):
        raise RuntimeError(f"Expected a clean {repo} checkout at {revision} in {path}")
    manifest = json.loads((path / "lake-manifest.json").read_text())
    if [p["rev"] for p in manifest["packages"] if p["name"] == "mathlib"] != [mathlib]:
        raise RuntimeError(f"Unexpected mathlib pin in {repo}")
    if (path / "lean-toolchain").read_text().strip() != toolchain:
        raise RuntimeError(f"Unexpected upstream Lean pin in {repo}")
    return path


def imports(path, lean, roots=None):
    # Lean reads the headers, including nested comments and implicit imports.
    files = git(path, "-c", "core.quotePath=false", "ls-files", "*.lean").splitlines()
    if roots is None:
        return read_headers(path, lean, files)
    # For focused builds, scan only local imports of the requested roots.
    tracked = {f[:-5].replace("/", "."): f for f in files}
    graph, pending = {}, set(roots)
    while pending:
        batch = read_headers(path, lean, [tracked[m] for m in sorted(pending)])
        graph.update(batch)
        pending = {m for deps in batch.values() for m in deps if m in tracked and m not in graph}
    return graph


def read_headers(path, lean, files):
    graph = {}
    for start in range(0, len(files), 512):
        batch = files[start:start + 512]
        parsed = json.loads(subprocess.check_output([lean, "-j1", "--deps-json", *batch], cwd=path))
        if len(parsed["imports"]) != len(batch):
            raise RuntimeError("Lean returned an incomplete batch")
        for file, row in zip(batch, parsed["imports"]):
            module = file[:-5].replace("/", ".")
            if row["errors"] or module in graph:
                raise RuntimeError(f"Invalid or duplicated module {file}: {row['errors']}")
            graph[module] = sorted({i["module"] for i in row["result"]["imports"]})
    return graph


def reachable(graph, entry):
    pending, seen, external = [entry], set(), set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        for dep in graph[name]:
            if dep in graph:
                pending.append(dep)
            elif dep.split(".")[0] in {"Init", "Mathlib", "Lean", "Batteries"} or dep == FROZEN:
                external.add(dep)
            else:
                raise RuntimeError(f"Unresolved import {dep} in {name}")
    return seen, external


def inventory(repo, graph):
    entries = [SMOOTH, TOPOLOGICAL] if repo == UPSTREAM else ["Submission"]
    roots, included = {}, set()
    for entry in entries:
        local, external = reachable(graph, entry)
        if SMOOTH not in local or (entry != SMOOTH and TOPOLOGICAL not in local):
            raise RuntimeError(f"Missing Poincaré module under {entry}")
        if (FROZEN in external) != (entry == "Submission"):
            raise RuntimeError(f"Unexpected MathDB target boundary under {entry}")
        roots[entry] = {"local_modules": len(local), "external_imports": sorted(external)}
        included.update(local)
    return {"revision": REVISIONS[repo], "roots": roots,
            "imports": {m: graph[m] for m in sorted(included)}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--fetch", action="store_true", help="download missing reference checkouts")
    args = parser.parse_args()
    lean = os.environ.get("LEAN") or "lean"
    version = subprocess.check_output([lean, "--version"], text=True).strip()
    scanner = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    if f"version {scanner}," not in version:
        raise RuntimeError(f"Use the Proofs Lean {scanner} header scanner, got {version}")
    report = {"scanner": version, "mathlib": MATHLIB, "projects": {}}
    for repo, revision in REVISIONS.items():
        graph = imports(checkout(repo, revision, args.fetch), lean)
        project = inventory(repo, graph)
        report["projects"][repo] = project
        for entry, info in project["roots"].items():
            print(f"{repo} {entry}: {info['local_modules']} local modules")
    REPORT.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=REPORT.parent) as tmp:
        result = Path(tmp) / "imports.json"
        result.write_text(json.dumps(report, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
        result.replace(REPORT)
    print(REPORT)


if __name__ == "__main__":
    main()
