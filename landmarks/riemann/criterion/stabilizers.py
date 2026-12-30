"""Prove the five conditional endpoints using a saved stabilizer estimate."""
import hashlib
import os
from pathlib import Path

from certificate import replace_program
from measure import follow_local, local_modules
from module_replay import ROOT, extract, tools, verify
from inequality.stabilizers import check as local
from inequality.spread.moments import MATHLIB


def audit(work, lean, previous):
    modules = ("Background", "Positive", "Analytic", "Systems", "Model", "Averaging", "Stabilizers")
    graph = local_modules(work, lean, modules)
    root = "Criterion.fromStabilizers"
    required = {"Projection.LocalEstimates", "Construction.Fields", "And", "RiemannHypothesis",
                "RiemannZetaZerosOnLine", "DirichletLNonvanishingRightOfHalf",
                "DirichletLZerosOnLine", "PrimitiveDirichletLZerosOnLine"}
    if set(graph[root]["type_refs"]) != required:
        raise ValueError("Changed conclusion or local stabilizer assumptions")
    bodies = follow_local(graph, root)
    path = {"Projection.momentsOfLocal", "Inequality.Stabilizers.Inputs.moments",
            "Inequality.Stabilizers.LocalData.witness", "Inequality.Stabilizers.Estimate.weighted",
            "Inequality.Stabilizers.Frames.total", "Inequality.Stabilizers.Frames.localBound",
            "Transported.absorb", "Criterion.fromMoments", *previous["milestones"]}
    if path - bodies:
        raise ValueError(f"Missing stabilizer proof steps: {sorted(path - bodies)}")
    terms = sorted(n for n in bodies if n.startswith("Transported."))
    expected = sorted([*previous["omega_translations"], "Transported.absorb"])
    if terms != expected:
        raise ValueError(f"Changed proof-body dependencies: {set(terms) ^ set(expected)}")
    size = len(follow_local(graph, root, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size,
            "omega_translations": terms, "milestones": sorted(path)}


def replay(work, previous):
    digest = hashlib.sha256((work / "Averaging.lean").read_bytes()).hexdigest()
    if previous["root"] != "Criterion.fromMoments" or digest != previous["averaging_sha256"]:
        raise ValueError("Expected the verified Averaging module")
    lean, _, receiver = tools()
    path = local.HERE / "absorb.omg"
    record, proof = extract(lean, receiver, work, path)
    if record["definitions"] != ["absorb"]:
        raise ValueError("Expected exactly the saved absorb definition")
    local.controls(path.read_text(), work)
    source = local.body(work)
    restored = replace_program(source, *proof)
    if source == restored:
        raise ValueError("The saved definition was not substituted")
    generated = work / "Stabilizers.lean"
    target = Path(__file__).with_name("Stabilizers.lean")
    generated.write_text("\n".join(["import Averaging", restored, target.read_text()]))
    result = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work,
                         "-o", generated.with_suffix(".olean"), generated],
                        cwd=MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)))
    required = {"'Transported.absorb' does not depend on any axioms"}
    for name in ["Inequality.Stabilizers.Frames.total", "Projection.momentsOfLocal",
                 "Criterion.fromStabilizers"]:
        required.add(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not required.issubset(result.splitlines()):
        raise ValueError(result)
    return {**audit(work, lean, previous), "averaging_sha256": digest,
            "stabilizers_sha256": hashlib.sha256(generated.read_bytes()).hexdigest(),
            "stabilizers": {path.relative_to(ROOT).as_posix(): record}}
