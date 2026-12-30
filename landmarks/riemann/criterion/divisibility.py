"""Trace the two saved index proofs through all five conditional endpoints."""
import hashlib
import os
from pathlib import Path

from certificate import replace_program
from construction.quadratic.check import PARENTS
from inequality.divisibility import check as index
from inputs import MATHLIB
from measure import follow_local, local_modules
from module_replay import ROOT, extract, tools, verify

USES = {"divisor_bound": "Inequality.Divisibility.Place.divisor",
        "index_budget": "Inequality.Divisibility.Data.total"}


def audit(work, lean, previous):
    modules = (*PARENTS, *previous["quadratic_sha256"], "Projectors", "Divisibility")
    graph = local_modules(work, lean, modules)
    root = "Criterion.fromDivisibility"
    expected = set(graph[previous["root"]]["type_refs"]) - {"Projection.ProjectorEstimates"}
    if set(graph[root]["type_refs"]) != expected | {"Projection.DivisibilityEstimates"}:
        raise ValueError("Only the projector estimates should change")
    required = {
        *previous["milestones"], previous["root"], "Projection.projectorsOfDivisibility",
        "Inequality.Divisibility.Inputs.projectors", "Inequality.Divisibility.single",
        "Inequality.Divisibility.Chain.matrix", "Inequality.Divisibility.Chain.integral",
        "Inequality.Divisibility.Place.scalar_value", "Inequality.Divisibility.Place.normalize",
        "Inequality.Divisibility.Place.exponent_iff", *USES.values(),
    }
    bodies = follow_local(graph, root)
    if required - bodies:
        raise ValueError(f"Missing local index proofs: {sorted(required - bodies)}")
    for name, caller in USES.items():
        if f"Transported.{name}" not in graph[caller]["body_refs"]:
            raise ValueError(f"{caller} must use the saved {name} proof directly")
    terms = sorted(name for name in bodies if name.startswith("Transported."))
    expected = sorted([*previous["omega_translations"], *(f"Transported.{n}" for n in USES)])
    if terms != expected:
        raise ValueError(f"Changed index proof dependencies: {set(terms) ^ set(expected)}")
    size = len(follow_local(graph, root, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size, "omega_translations": terms,
            "milestones": sorted(required)}


def replay(work, previous):
    if previous["root"] != "Criterion.fromProjectors":
        raise ValueError("Expected the checked projector estimates")
    parents = {"Projectors": previous["projectors_sha256"], **previous["quadratic_sha256"]}
    for module, digest in parents.items():
        if hashlib.sha256((work / f"{module}.lean").read_bytes()).hexdigest() != digest:
            raise ValueError(f"Changed input module {module}")

    lean, _, receiver = tools()
    path = index.HERE / "divisor.omg"
    record, proof = extract(lean, receiver, work, path)
    if record["definitions"] != list(USES):
        raise ValueError("Expected both local and global index proofs")
    index.controls(path.read_text(), work)
    original = index.body(work)
    restored = replace_program(original, *proof)
    if original == restored:
        raise ValueError("The saved index proofs were not substituted")
    source = work / "Divisibility.lean"
    target = Path(__file__).with_name(source.name)
    axioms = [f"#print axioms Transported.{name}" for name in USES]
    source.write_text("\n".join(["import Projectors", restored, target.read_text(), *axioms]))
    command = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    log = verify.run([*command, "-o", source.with_suffix(".olean"), source], cwd=MATHLIB, env=env)
    challenge = work / "DivisibilityChallenge.lean"
    challenge.write_text(target.with_name(challenge.name).read_text())
    verify.run([*command, challenge], cwd=MATHLIB, env=env)
    expected = {f"'Transported.{name}' does not depend on any axioms" for name in USES}
    for name in ("Inequality.Divisibility.single", "Projection.projectorsOfDivisibility",
                 "Criterion.fromDivisibility"):
        expected.add(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not expected.issubset(log.splitlines()):
        raise ValueError(log)
    return {**audit(work, lean, previous), "quadratic_sha256": previous["quadratic_sha256"],
            "projectors_sha256": previous["projectors_sha256"],
            "divisibility_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
            "divisibility": {path.relative_to(ROOT).as_posix(): record}}
