"""Compare compiled proofs of DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine."""

import argparse
from functools import cache
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE.parent), str(ROOT / "tools/dependencies"), str(ROOT / "tools/correspondence")]

from baseline import PIN, REPO
from dependent import parse_omega, render
from landmarks import challenge_source
from measure import compile_graph, count, summarize, verify

UPSTREAM = "New.zeros_on_line"
PRIMITIVE = "Reflection.zeros_on_line"
ROOTS = [UPSTREAM, PRIMITIVE]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
SOURCES = HERE / "sources"


def inputs():
    files = ("Statements", "Lib/Analytic/ZeroSymmetry", "New/Main")
    upstream = subprocess.check_output(
        ["git", "show", *(f"{PIN}:grh/src/{name}.lean" for name in files)], cwd=REPO)
    primitive = render(parse_omega((HERE / "primitive.omg").read_text()), True)
    terms = parse_omega((HERE.parent / "from_strip.omg").read_text())
    proof = render([term for term in terms if term.signature.name in {"exclude", "from_strip"}], True)
    strip = challenge_source("strip", proof.removeprefix("import Init.Prelude\n"))
    return b"".join([upstream, primitive.encode(), (HERE / "Primitive.lean").read_bytes(),
                     (HERE / "Equivalence.lean").read_bytes(), strip.encode(),
                     (HERE / "Shared.lean").read_bytes(), (HERE / "Direct.lean").read_bytes()])


@cache
def sections(data):
    """Run Omega once per input and verify the whole response before decoding any labels."""
    if hashlib.sha256(data).hexdigest() != (SOURCES / "input.sha256").read_text().strip():
        raise ValueError("Changed reflection sources")
    output = subprocess.check_output(
        [verify.COMPILER / "target/debug/omega", "run", "build.omg"], cwd=SOURCES, input=data,
        env=dict(os.environ, OMEGA_LIBRARY_ROOT=str(verify.COMPILER / "source/library")))
    if hashlib.sha256(output).hexdigest() != (SOURCES / "output.sha256").read_text().strip():
        raise ValueError("Changed reflection route assembly")
    return tuple((frozenset(names.decode("ascii").split()), text)
                 for names, text in (part.split(b"\n", 1) for part in output.split(b"\0")))


def assemble(routes, bundles=()):
    """Include each shared section once, then append the joint theorems in request order."""
    parts = sections(inputs())
    common = b"".join(text for uses, text in parts if not uses.isdisjoint(routes))
    return common + b"".join(text for name in bundles for uses, text in parts if f"Joint.{name}" in uses)


def source():
    return assemble(["comparison"])


def local_cost(graph, root):
    pending, reached, external = [root], set(), set()
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        row = graph.get(name)
        if row is None or row["module"] != "Measured":
            external.add(name)
            continue
        if row["kind"] == "axiom":
            raise ValueError(f"Unexpected local axiom: {name}")
        reached.add(name)
        pending.extend(row["type_refs"] + row["body_refs"] + row["structure_refs"])
    if not {root, "DirichletLNonvanishingRightOfHalf", "DirichletLZerosOnLine"} <= reached:
        raise ValueError(f"Missing common endpoint or definitions for {root}")
    if root == PRIMITIVE:
        if "Transported.reflect_zero" not in reached:
            raise ValueError("The primitive argument skipped the translated Omega proof")
        if any(name.startswith("New.") for name in reached):
            raise ValueError("The primitive argument borrowed an upstream proof")
    elif "New.gammaFactor_eq_zero_or_LFunction_one_sub_eq_zero" not in reached:
        raise ValueError("Missing upstream zero symmetry proof")
    return {**count(graph, reached), "names": sorted(reached),
            "direct_imported_declarations": len(external)}


def compare(full=False):
    text = source()
    reports = [f"'{root}' depends on axioms: [{', '.join(AXIOMS)}]" for root in ROOTS]
    graph = compile_graph(text, ROOTS, mathlib=True, local=not full, required_reports=reports)
    result = {
        "grh_commit": PIN,
        "lean_commit": verify.LEAN_COMMIT,
        "mathlib_commit": (ROOT / "mathlib-revision").read_text().strip(),
        "source_sha256": hashlib.sha256(text).hexdigest(),
        "axioms_per_root": AXIOMS,
        "local": {root: local_cost(graph, root) for root in ROOTS},
    }
    if full:
        rows = [summarize(graph, root, AXIOMS) for root in ROOTS]
        for row in rows:
            if row["refused"] or set(row["axioms"]) != set(AXIOMS):
                raise ValueError(f"Unexpected full dependency closure: {row}")
        result["full"] = {row["root"]: row["full"] for row in rows}
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also walk transitive Mathlib terms")
    print(json.dumps(compare(parser.parse_args().full), indent=2))
