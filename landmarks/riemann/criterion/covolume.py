"""Recover the Omega height argument and derive the long-form bound on the same system."""
import hashlib
import os
from pathlib import Path

from certificate import replace_program
from construction.quadratic.check import PARENTS
from inequality.check import excerpts
from inputs import MATHLIB
from measure import follow_local, local_modules
from module_replay import ROOT, extract, tools, verify
from reflection.factors.check import translated
from translate import check_omega

HERE = Path(__file__).resolve().parent
VOLUME = HERE.parent / "inequality/covolume"
ROOT_THEOREM = "Criterion.fromCovolume"


def height_base():
    prefix = "Lib/General/"
    source = excerpts(VOLUME / "sources", prefix + "Analysis/GaussianIntegral",
                      prefix + "LinearAlgebra/MinorProducts", prefix + "LinearAlgebra/HermitianMatrices",
                      prefix + "LinearAlgebra/GramDeterminant", prefix + "Geometry/GaloisCovers")
    return "\n\n".join([source, *((VOLUME / f"{name}.lean").read_text() for name in
                                  ("Orbit", "Formula", "Heights", "Completion", "Volume", "Clearing"))])


def controls(source, work):
    for original, altered in (
        ("cancels, twisted)", "change, twisted)"),
        ("price, integral)", "integral, price)"),
        ("index), volume), change,", "index), volume), cancels,"),
    ):
        if source.count(original) != 1:
            raise ValueError(f"Expected one instance of {original}")
        try:
            check_omega(source.replace(original, altered), work)
        except ValueError as error:
            if "declaration `recover_height`" in str(error) and "TypeMismatch" in str(error):
                continue
            raise
        raise ValueError(f"Accepted a damaged height proof: {altered}")
    print("Omega refused two wrong equalities and a reversed height argument.", flush=True)


def audit(work, lean, previous, modules):
    graph = local_modules(work, lean, (*PARENTS, *previous["quadratic_sha256"],
                                      "Projectors", "Divisibility", *modules))
    names = (
        "Inputs.divisibility", "long", "completion_cost", "room", "two_charges",
        "Bounds.height", "Twists.scaled_height", "Twists.at_prime", "integral_det",
        "extended_mem", "volume_change", "complete", "conjugate", "nonzero",
        "Valuations.lower", "Valuations.formula", "Valuations.rational", "Valuations.natural",
        "algebraic", "rational_product",
    )
    required = {*previous["milestones"], previous["root"], "Projection.divisibilityOfCovolume",
                "New.exists_ringEquiv_extend", "New.exists_extend_basis_of_span_eq_top",
                "New.fischer_det_inequality", "New.norm_det_pairing_sq_le",
                *("Inequality.Covolume." + name for name in names)}
    bodies = follow_local(graph, ROOT_THEOREM)
    if required - bodies:
        raise ValueError(f"Missing height proof steps: {sorted(required - bodies)}")
    saved = "Transported.recover_height"
    if saved not in graph["Inequality.Covolume.Bounds.height"]["body_refs"]:
        raise ValueError("The height comparison must use the saved Omega proof")
    terms = sorted(name for name in bodies if name.startswith("Transported."))
    if terms != sorted([*previous["omega_translations"], saved]):
        raise ValueError("Unexpected Omega dependencies in the long-form estimate")
    size = len(follow_local(graph, ROOT_THEOREM, full=True))
    print(f"Verified {size} local declarations and {len(terms)} Omega translations from {ROOT_THEOREM}.")
    return {"root": ROOT_THEOREM, "reachable_local_declarations": size,
            "omega_translations": terms, "milestones": sorted(required)}


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def replay(work, previous):
    if previous["root"] != "Criterion.fromDivisibility":
        raise ValueError("Expected the local matrix proof")
    parents = {"Divisibility": previous["divisibility_sha256"], "Projectors": previous["projectors_sha256"],
               **previous["quadratic_sha256"]}
    for module, expected in parents.items():
        if digest(work / f"{module}.lean") != expected:
            raise ValueError(f"Changed input module {module}")
    lean, _, receiver = tools()
    path = VOLUME / "height.omg"
    record, proof = extract(lean, receiver, work, path)
    if record["definitions"] != ["recover_height"]:
        raise ValueError("Expected the height recovery proof")
    controls(path.read_text(), work)
    original = translated(path.read_text(), work)
    restored = replace_program(original, *proof)
    if restored == original:
        raise ValueError("The saved proof was not substituted")
    modules = {"HeightBase": height_base(), "Covolume": "\n".join([
        "import HeightBase", restored,
        *((VOLUME / f"{name}.lean").read_text() for name in ("Twists", "Costs", "Long")),
        (HERE / "Covolume.lean").read_text(),
    ])}
    command = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    env = dict(os.environ, LEAN_PATH=str(work))
    for name, text in modules.items():
        source = work / f"{name}.lean"
        source.write_text(text)
        log = verify.run([*command, "-o", source.with_suffix(".olean"), source], cwd=MATHLIB, env=env)
        print(f"Checked {name}.lean", flush=True)
    required = {"'Transported.recover_height' does not depend on any axioms"}
    for name in ("Inequality.Covolume.Valuations.formula", "Inequality.Covolume.long", ROOT_THEOREM):
        required.add(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    if not required.issubset(log.splitlines()):
        raise ValueError(log)
    challenge = work / "CovolumeChallenge.lean"
    challenge.write_text((HERE / challenge.name).read_text())
    verify.run([*command, challenge], cwd=MATHLIB, env=env)
    damaged = work / "ChangedCosts.lean"
    damaged.write_text(challenge.read_text().replace("2 * loss", "loss").replace("45 ≤ D.logB", "44 ≤ D.logB"))
    failure = verify.run([*command, damaged], cwd=MATHLIB, env=env, expected=(1,))
    if failure.count("error:") != 2 or not all(fragment in failure for fragment in (
        "Changed scales or field parameters", "Type mismatch", "Covolume.long", "W.main - loss"
    )):
        raise ValueError(failure)
    print("Lean refused both the weaker cutoff and the single-loss estimate.", flush=True)
    return {**audit(work, lean, previous, modules), "inputs_sha256": parents,
            "generated_sha256": {name: digest(work / f"{name}.lean") for name in modules},
            "covolume": {path.relative_to(ROOT).as_posix(): record}}
