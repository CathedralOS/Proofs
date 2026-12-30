"""Check the weighted prime number theorem from the pinned source and Omega ports."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

if __package__:
    from .boundary import HERE, ROOT, MATHLIB, inputs, premises, sources
else:
    from boundary import HERE, ROOT, MATHLIB, inputs, premises, sources

from estimate.premises import scales
from characters.comparison import integral
from reflection.factors.check import translated
from translate import pinned_tools
import verify


def imports():
    return "\n".join("import Mathlib." + name for name in (
        "Analysis.Complex.Hadamard",
        "Analysis.Complex.Liouville",
        "Analysis.Complex.RemovableSingularity",
        "Tactic.GRewrite.Elab",
    ))


def background(work):
    """Replace the extracted remainder definitions with the character proofs."""
    estimate = HERE.parent / "estimate"
    characters = HERE.parent / "criterion/characters"
    twist = translated((characters / "twist.omg").read_text(), work)
    clip = translated((HERE / "clipped.omg").read_text(), work)
    floor = translated((estimate / "floor.omg").read_text(), work)
    # The Omega extractor streams all three fragments together.
    replay, regularity, targets = sources()
    # Retain the other two pinned goals required by criterion/check.py.
    head = "namespace New\nopen Filter Nat\nset_option linter.unusedVariables false"
    _, goals = inputs().split(head)
    return "\n".join([
        imports(), integral(twist), head + goals, premises(), scales(),
        floor, (estimate / "Floor.lean").read_text(), regularity,
        clip, (HERE / "Lipschitz.lean").read_text(), targets, (HERE / "Weighted.lean").read_text(),
        replay,
        (HERE / "Assemble.lean").read_text(),
    ])


def wrong_goals():
    # Keep the same proof bodies and mutate only independent extracted targets.
    _, _, headers = sources()
    transform = headers.split("def Transform", 1)[1].split("def RealAtOne", 1)[0]
    region = headers.split("def MeanRegion", 1)[1].split("def Tauberian", 1)[0]
    if transform.count("logDerivMean d q s / s") != 1 or region.count("^ 26") != 2:
        raise ValueError("Unexpected analytic targets")
    return "\n".join([
        "import WeightedPNT", "set_option linter.unusedVariables false",
        "open Complex New Set Filter MeasureTheory", "open scoped Real Nat",
        "def MissingDivision" + transform.replace("logDerivMean d q s / s", "logDerivMean d q s"),
        "def UnchangedExponent" + region.replace("^ 26", "^ 25"),
        "example : MissingDivision := @New.integral_primeRemainder",
        "example : UnchangedExponent := Remainder.meanRegion @New.eventually_norm_logDeriv_entireL_le",
    ])


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    revision = verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip()
    if revision != (ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    path = work / "WeightedPNT.lean"
    path.write_text(background(work))
    cmd = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    report = verify.run([*cmd, "-o", path.with_suffix(".olean"), path], cwd=MATHLIB)
    expected = "'Remainder.primeNumber' depends on axioms: [propext, Classical.choice, Quot.sound]"
    if expected not in report.splitlines():
        raise RuntimeError(report)
    print(expected)
    controls(work, lean)


def controls(work, lean, module="WeightedPNT"):
    # The larger criterion check can share this challenge with its assembled module.
    cmd = [lean.with_name("lake"), "env", lean, "-j1", "-R", work]
    negative = work / "WrongPNTGoals.lean"
    negative.write_text(wrong_goals().replace("import WeightedPNT", f"import {module}"))
    refusal = verify.run([*cmd, negative], cwd=MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)),
                         expected=(1,))
    if refusal.count("Type mismatch") != 2 or not all(
            name in refusal for name in ("MissingDivision", "Remainder.meanRegion", "^ 25", "^ 26")):
        raise RuntimeError(refusal)
    print("Lean rejected the missing division by s and the unadjusted exponent 25.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
