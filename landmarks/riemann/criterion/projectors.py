"""Trace the construction of the two commuting projections to all five statements."""
import hashlib
import os
from pathlib import Path

from construction.quadratic.check import PARENTS
from inequality.isometry import check as isometry
from inputs import MATHLIB
from measure import follow_local, local_modules
from module_replay import tools, verify


def audit(work, lean, previous):
    modules = (*PARENTS, *previous["generated_sha256"], "Projectors")
    graph = local_modules(work, lean, modules)
    root = "Criterion.fromProjectors"
    expected = (set(graph["Criterion.fromQuadratic"]["type_refs"]) - {"Projection.LocalEstimates"})
    if set(graph[root]["type_refs"]) != expected | {"Projection.ProjectorEstimates"}:
        raise ValueError("Only the system estimate should change")
    required = {
        *previous["milestones"], previous["root"], "Projection.localOfProjectors",
        "Inequality.Isometry.Inputs.localBounds", "Inequality.Isometry.Data.localData",
        "Inequality.Isometry.near", "Inequality.Isometry.Factor.prime",
        "Inequality.Isometry.Factor.defect", "Inequality.Isometry.Translates.intertwine",
        "Inequality.Isometry.Coefficients.contraction", "Inequality.Isometry.both_projection",
    }
    bodies = follow_local(graph, root)
    if required - bodies:
        raise ValueError(f"Missing projection steps: {sorted(required - bodies)}")
    terms = sorted(name for name in bodies if name.startswith("Transported."))
    if terms != previous["omega_translations"]:
        raise ValueError("The projection step must retain all prior Omega dependencies")
    size = len(follow_local(graph, root, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size, "omega_translations": terms,
            "milestones": sorted(required)}


def replay(work, previous):
    if previous["root"] != "Criterion.fromQuadratic":
        raise ValueError("Expected the concrete quadratic fields")
    for module, digest in previous["generated_sha256"].items():
        if hashlib.sha256((work / f"{module}.lean").read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed input module {module}")
    lean, _, _ = tools()
    source = work / "Projectors.lean"
    target = Path(__file__).with_name("Projectors.lean")
    source.write_text("\n".join(["import Realize", isometry.body(), target.read_text()]))
    command = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    log = verify.run([*command, "-o", source.with_suffix(".olean"), source], cwd=MATHLIB, env=env)
    challenge = work / "ProjectorChallenge.lean"
    challenge.write_text(target.with_name(challenge.name).read_text())
    verify.run([*command, challenge], cwd=MATHLIB, env=env)
    for name in ("Inequality.Isometry.near", "Projection.localOfProjectors", "Criterion.fromProjectors"):
        if f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log.splitlines():
            raise ValueError(log)
    return {**audit(work, lean, previous), "quadratic_sha256": previous["generated_sha256"],
            "projectors_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
