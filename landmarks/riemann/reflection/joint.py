"""Compare the four routes to all five statements on a common half-plane premise."""
import argparse
from functools import cache
import hashlib
import json
import os
import subprocess

from comparison import AXIOMS, HERE, PIN, ROOT, compile_graph, count, parse_omega, render, upstream, verify
from landmarks import challenge_source
from measure import reachable, summarize

ROUTES = {
    "upstream": (False, False),
    "sharedZeta": (False, True),
    "primitive": (True, False),
    "both": (True, True),
}
IMPORT = "import Mathlib.NumberTheory.LSeries.Nonvanishing"
BASELINES = ["primitive", "both"]
CANDIDATES = ("sharedStrip", "sharedReflection", "direct")
SOURCES = HERE / "sources"


def prelude(routes):
    variants = [ROUTES[name] for name in routes]
    chunks = [IMPORT, "import Init.Prelude", upstream("Statements", "Mathlib")]
    if any(not primitive or not shared for primitive, shared in variants):
        main = upstream("New/Main", "New.Reduction.OneSidedBound")
        prelude, rest = main.split("lemma New.zeros_on_line ")
        strip, zeta = rest.split("lemma New.zeta_zeros_on_line ")
        if any(not primitive for primitive, _ in variants):
            chunks.extend(["section", upstream("Lib/Analytic/ZeroSymmetry", "Lib.Base"),
                           "end"])
        chunks.extend(["section", prelude.rsplit("/--", 1)[0]])
        if any(not primitive for primitive, _ in variants):
            chunks.append("lemma New.zeros_on_line " + strip.rsplit("/--", 1)[0])
        if any(not shared for _, shared in variants):
            chunks.append("lemma New.zeta_zeros_on_line " + zeta)
        chunks.append("end")

    if any(primitive for primitive, _ in variants):
        header, body = (HERE / "Primitive.lean").read_text().split("\n", 1)
        if header != IMPORT:
            raise ValueError("Expected common import")
        proof = render(parse_omega((HERE / "primitive.omg").read_text()), True)
        adapters, _ = (HERE / "Equivalence.lean").read_text().split("theorem equivalent ")
        chunks.extend([proof.removeprefix("import Init.Prelude\n"), body, adapters, """
theorem zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine :=
  allCharacters (fromHalfPlane h)
end Reflection
"""])
    if any(shared for _, shared in variants):
        terms = parse_omega((HERE.parent / "from_strip.omg").read_text())
        proof = render([term for term in terms if term.signature.name in {"exclude", "from_strip"}], True)
        header, body = challenge_source("strip", proof.removeprefix("import Init.Prelude\n")).split("\n", 1)
        if header != IMPORT:
            raise ValueError("Expected common import")
        chunks.append(body)
    return "\n".join(chunks).encode()


def inputs():
    return prelude(BASELINES) + (HERE / "Shared.lean").read_bytes() + (HERE / "Direct.lean").read_bytes()


@cache
def assemble(data):
    """Run the formatter once per input, outside the timed Lean builds."""
    if hashlib.sha256(data).hexdigest() != (SOURCES / "input.sha256").read_text().strip():
        raise ValueError("Changed reflection prelude or adapter")
    output = subprocess.check_output(
        [verify.COMPILER / "target/debug/omega", "run", "build.omg"], cwd=SOURCES, input=data,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (SOURCES / "output.sha256").read_text().strip():
        raise ValueError("Changed reflection route assembly")
    return dict(zip([*ROUTES, *CANDIDATES, "program"], output.split(b"\0"), strict=True))


def source(routes):
    names = tuple(routes)
    prefix = prelude(names)
    bundles = assemble(inputs())
    return b"\n".join([prefix, *(bundles[name] for name in names)])


def reports(routes):
    return [f"'Joint.{name}' depends on axioms: [{', '.join(AXIOMS)}]" for name in routes]


def measure(graph, route, full):
    root = "Joint." + route
    if full:
        summary = summarize(graph, root, AXIOMS)
        if summary["refused"] or set(summary["axioms"]) != set(AXIOMS):
            raise ValueError(f"Unexpected axiom closure for {root}")
        used = reachable(graph, [root])
    else:
        used = set()
        pending = [root]
        while pending:
            name = pending.pop()
            if name in used or name not in graph:
                continue
            used.add(name)
            row = graph[name]
            if row["kind"] == "axiom":
                raise ValueError(f"Unexpected local axiom {name}")
            pending.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    local = {name for name in used if graph[name]["module"] == "Measured"}
    primitive, shared = ROUTES[route]
    for name, required in {
        root: True,
        "DirichletLNonvanishingRightOfHalf": True,
        "DirichletLZerosOnLine": True,
        "PrimitiveDirichletLZerosOnLine": True,
        "RiemannZetaZerosOnLine": True,
        "Transported.reflect_zero": primitive,
        "New.zeros_on_line": not primitive,
        "Transported.from_strip": shared,
        "New.zeta_zeros_on_line": not shared,
    }.items():
        if (name in local) != required:
            raise ValueError(f"Unexpected dependency for {root}: {name}")
    result = {"local": count(graph, local)}
    if full:
        result["full"] = count(graph, used)
    return result


def compare(full):
    text = source(ROUTES)
    graph = compile_graph(text, ["Joint." + name for name in ROUTES], True,
                          local=not full, required_reports=reports(ROUTES))
    return {
        "grh_commit": PIN, "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": hashlib.sha256(text).hexdigest(),
        "axioms_per_root": AXIOMS,
        "routes": {route: measure(graph, route, full) for route in ROUTES},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="include all imported declarations")
    print(json.dumps(compare(parser.parse_args().full), indent=2))
