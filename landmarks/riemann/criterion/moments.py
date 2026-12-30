"""Replace the selection hypothesis by moment estimates on the full record."""
import hashlib
import os
from pathlib import Path

from measure import follow_local, local_modules
from module_replay import ROOT, extract, tools, verify
from certificate import replace_program
from inequality.spread import check as spread
from inequality.spread.rounding import check as rounding


def audit(work, lean, expected_terms):
    modules = ("Background", "Positive", "Analytic", "Systems", "Model", "Averaging")
    graph = local_modules(work, lean, modules)
    root = "Criterion.fromMoments"
    required = {"Projection.Moments", "Construction.Fields", "And", "RiemannHypothesis",
                "RiemannZetaZerosOnLine", "DirichletLNonvanishingRightOfHalf",
                "DirichletLZerosOnLine", "PrimitiveDirichletLZerosOnLine"}
    if set(graph[root]["type_refs"]) != required:
        raise ValueError("Changed conclusion or moment assumptions")
    bodies = follow_local(graph, root)
    path = {"Projection.averaged", "Projection.sharp20", "Inequality.Spread.comparison20",
            "Inequality.Spread.roundedEnough", "New.isSpread_of_second_moment", "Transported.contract",
            "Construction.available", "Projection.realize", "Projection.population",
            "Projection.remainder", "New.Data.totalRemainder_eq", "Criterion.fromArithmetic"}
    if path - bodies:
        raise ValueError(f"Missing proof steps: {sorted(path - bodies)}")
    terms = sorted(n for n in bodies if n.startswith("Transported."))
    if terms != sorted(expected_terms):
        raise ValueError(f"Changed proof-body dependencies: {set(terms) ^ set(expected_terms)}")
    size = len(follow_local(graph, root, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size,
            "omega_translations": terms, "milestones": sorted(path)}


def replay(work, projection):
    lean, _, receiver = tools()
    path = spread.HERE / "contract.omg"
    record, proof = extract(lean, receiver, work, path)
    spread.controls(path.read_text(), work)
    body = replace_program(spread.body(work), *proof)
    generated = work / "Averaging.lean"
    target = Path(__file__).with_name("Averaging.lean")
    generated.write_text("\n".join(["import Model", spread.imports(), body, rounding.comparison(),
                                    target.read_text()]))
    result = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work,
                         "-o", generated.with_suffix(".olean"), generated],
                        cwd=spread.MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)))
    required = {"'Transported.contract' does not depend on any axioms",
                "'Projection.sharp20' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "'Criterion.fromMoments' depends on axioms: [propext, Classical.choice, Quot.sound]"}
    if not required.issubset(result.splitlines()):
        raise ValueError(result)
    terms = [*projection["omega_translations"], "Transported.contract"]
    return {**audit(work, lean, terms), "model_sha256": projection["model_sha256"],
            "averaging_sha256": hashlib.sha256(generated.read_bytes()).hexdigest(),
            "selection": {path.relative_to(ROOT).as_posix(): record}}
