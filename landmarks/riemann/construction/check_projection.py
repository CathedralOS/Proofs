"""Audit the exact record projection and the conditional number-field interface."""
import argparse
import os
from functools import cache
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .replay import HERE, ROOT, MATHLIB
else:
    from check import main as construction
    from replay import HERE, ROOT, MATHLIB
from inputs import fragments, request, run_projection
from reflection.factors.check import translated
from measure import follow_local, local_modules
from translate import check_omega, pinned_tools
import verify


RECORD = HERE / "record"
SOURCES = RECORD / "sources"


@cache
def sections():
    shared = fragments()
    files = ("Fields", "Limits", "Counts", "Projection", "Realization", "Endpoints")
    local = b"".join((RECORD / f"{name}.lean").read_bytes() for name in files)
    headers = (shared.scales + "\n" + shared.construction + "\n").encode()
    body, endpoints, native = run_projection(SOURCES, request(SOURCES) + local + headers).split("\0")
    return body, endpoints, native


def model(transport, *, systems=False):
    body, endpoints, _ = sections()
    return "\n\n".join(["import Systems" if systems else "import Construction",
                        transport, body + (endpoints if systems else "")])


CLAIMS = ("Construction.Fields.classify", "Projection.realize", "Projection.supplied",
          "Projection.available", "Projection.starBound", "Projection.joint",
          "Projection.remainder", "Projection.population", "New.Data.totalRemainder_eq")


def controls(source, work):
    for step, wrong in (
        ("law(i, k)", "law(k, i)"),
        ("label(k), equal)", "label(j), equal)"),
        ("law(j, k)", "law(i, k)"),
    ):
        if source.count(step) != 1:
            raise ValueError(f"Expected one {step}")
        try:
            check_omega(source.replace(step, wrong), work)
        except ValueError as exc:
            if "declaration `principal`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise ValueError(f"Omega accepted {wrong}")
    print("Omega rejected all three changes of ideal-class evidence.", flush=True)


def audit(work, lean, systems):
    graph = local_modules(work, lean, ("Model",))

    def dependencies(root, *, full=False):
        return follow_local(graph, root, full=full)

    reached = dependencies("Projection.joint")
    required = set(CLAIMS) | {
        "Transported.principal", "New.Data.sum_aPlaces_primeSum",
        "New.Data.card_filter_mem_bPlaces", "New.Data.sum_log_weight",
        "New.Data.card_aPlaces", "New.Data.f_eq_card_aPlaces_mul",
        "New.Parameters.numInfPlaces_E", "New.primeRemainder_eq_sum",
    }
    if required - reached:
        raise ValueError(f"Missing compiled proof dependencies {sorted(required - reached)}")
    print(f"Reached {len(reached)} local declarations through proof bodies from Projection.joint.")
    if not systems:
        return

    core = local_modules(work, lean, ("Background", "Positive", "Analytic", "Systems"))
    if graph.keys() & core.keys():
        raise ValueError("Ambiguous projection declarations")
    graph.update(core)
    terms = {name for name in dependencies("Criterion.fromSystems") if name.startswith("Transported.")}
    if not {"Transported.advance", "Transported.separate_windows", "Transported.cancel_average"} <= terms:
        raise ValueError("Missing compiled system proofs")
    for name, premise in (("Criterion.fromRecord", "Projection.Main"),
                          ("Criterion.fromRealizedSystems", "Projection.Systems")):
        expected = {premise, "Construction.Fields", "And", "RiemannHypothesis",
                    "RiemannZetaZerosOnLine", "DirichletLNonvanishingRightOfHalf",
                    "DirichletLZerosOnLine", "PrimitiveDirichletLZerosOnLine"}
        actual = set(graph[name]["type_refs"])
        if actual != expected:
            raise ValueError(f"Unexpected endpoint references {sorted(actual ^ expected)}")
    if "Projection.joint" not in dependencies("Criterion.fromRecord"):
        raise ValueError("The main-inequality route omitted the joint projection")
    root = "Criterion.fromRealizedSystems"
    endpoint = dependencies(root)
    missing = {"Criterion.fromSystems", "Projection.systems", "Projection.realize",
               "Projection.population", "Projection.remainder", "New.Data.totalRemainder_eq",
               "Transported.principal", *terms} - endpoint
    if missing:
        raise ValueError(f"Missing proof dependencies {sorted(missing)}")
    proof_terms = sorted(n for n in endpoint if n.startswith("Transported."))
    size = len(dependencies(root, full=True))
    print(f"Verified {size} local declarations and "
          f"{len(proof_terms)} Omega translations from {root}.")
    return {"root": root, "reachable_local_declarations": size, "omega_translations": proof_terms}


def projection(work, *, systems=False, restore=None):
    lean = pinned_tools()
    source = (RECORD / "principal.omg").read_text()
    transport = translated(source, work)
    controls(source, work)
    if restore:
        transport = restore(transport)
    path = work / "Model.lean"
    claims = CLAIMS + (("Criterion.fromRecord", "Criterion.fromRealizedSystems") if systems else ())
    path.write_text("\n\n".join([
        model(transport, systems=systems), "#print axioms Transported.principal",
        *(f"#print axioms {name}" for name in claims)
    ]))
    cmd = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    log = verify.run([*cmd, "-o", path.with_suffix(".olean"), path], cwd=MATHLIB, env=env)
    expected = ["'Transported.principal' does not depend on any axioms"]
    expected.extend(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in claims)
    if not set(expected).issubset(log.splitlines()):
        raise RuntimeError(log)
    print(log, end="")
    dependencies = audit(work, lean, systems)
    altered = work / "WrongProjection.lean"
    altered.write_text("""import Model
open Projection New Estimate
variable [Construction.Fields] {P : Parameters} (D : Data P)
example : (project D).countB = D.bPlaces.card + 1 := rfl
example : (project D).totalRemainder = -D.totalRemainder := remainder D
example : Existence (fun _ _ => False) := Projection.available Projection.supplied
""")
    log = verify.run([*cmd, altered], cwd=MATHLIB, env=env, expected=(1,))
    if log.count("Type mismatch") != 3 or not all(
            goal in log for goal in ("D.bPlaces.card + 1", "-D.totalRemainder", "False")):
        raise RuntimeError(log)
    print("Lean rejected the wrong count, reversed remainder and different predicate.")
    return dependencies


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--native", action="store_true", help="print the adapter for the upstream Lean build")
    mode.add_argument("--systems", action="store_true", help="connect both routes to all five endpoints")
    args = parser.parse_args()
    if args.native:
        print(sections()[2], end="")
        raise SystemExit
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        work = Path(directory)
        if args.systems:
            from criterion import check
            check.main(work, depth=check.Depth.SYSTEMS)
        else:
            construction(work)
        projection(work, systems=args.systems)
