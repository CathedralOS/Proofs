"""Compare compiled proofs of DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine."""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path[:0] = [str(HERE.parent), str(ROOT / "tools/dependencies"), str(ROOT / "tools/correspondence")]

from baseline import PIN, REPO
from dependent import parse_omega, render
from measure import compile_graph, count, summarize, verify

UPSTREAM = "New.zeros_on_line"
PRIMITIVE = "Reflection.zeros_on_line"
ROOTS = [UPSTREAM, PRIMITIVE]
AXIOMS = ["propext", "Classical.choice", "Quot.sound"]


def upstream(file, dependency):
    path = f"grh/src/{file}.lean"
    raw = subprocess.check_output(["git", "show", f"{PIN}:{path}"], cwd=REPO).decode()
    header, body = raw.split("\n", 1)
    if header != f"import {dependency}":
        raise ValueError(f"Unexpected imports in {path}")
    return body


def source():
    statements = upstream("Statements", "Mathlib")
    symmetry = upstream("Lib/Analytic/ZeroSymmetry", "Lib.Base")
    main = upstream("New/Main", "New.Reduction.OneSidedBound")
    before_zeta, _ = main.split("lemma New.zeta_zeros_on_line ")
    step, _ = before_zeta.rsplit("/--", 1)
    header, primitive = (HERE / "Primitive.lean").read_text().split("\n", 1)
    if header != "import Mathlib.NumberTheory.LSeries.Nonvanishing":
        raise ValueError("Unexpected Mathlib import")
    generated = render(parse_omega((HERE / "primitive.omg").read_text()), True)
    adapters, _ = (HERE / "Equivalence.lean").read_text().split("theorem equivalent ")
    return "\n".join([header, generated, statements, "section", symmetry, "end",
                      "section", step, "end", primitive, adapters, """
theorem zeros_on_line (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine :=
  allCharacters (fromHalfPlane h)
end Reflection

example : DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine := New.zeros_on_line
example : DirichletLNonvanishingRightOfHalf → DirichletLZerosOnLine := Reflection.zeros_on_line

#print axioms New.zeros_on_line
#print axioms Reflection.zeros_on_line
"""]).encode()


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
