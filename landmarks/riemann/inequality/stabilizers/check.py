"""Derive the translate moment and comparison from local stabilizer estimates."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from inequality.spread import check as spread
from inequality.spread.rounding import check as rounding
from translate import check_omega, pinned_tools
import verify


def body(work):
    """Append after spread.body(work) and rounding.comparison()."""
    return "\n".join([
        spread.translated((HERE / "absorb.omg").read_text(), work),
        (HERE / "Frames.lean").read_text(),
        (HERE / "Local.lean").read_text(),
    ])


def controls(source, work):
    for before, after in [
        ("charge, first, second)", "charge, second, first)"),
        ("share, retained,", "share, first,"),
        ("budget, charge,", "budget, regular,"),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Expected exactly one occurrence of {before}")
        try:
            check_omega(source.replace(before, after), work)
        except ValueError as exc:
            if "declaration `absorb`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega refused swapped summands, a missing sign and the wrong cancellation.", flush=True)


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=spread.MATHLIB).strip() != (
            spread.ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    proof = body(work)
    controls((HERE / "absorb.omg").read_text(), work)
    names = ["Frames.total", "Estimate.weighted", "LocalData.witness", "enough", "comparison20"]
    terms = ["contract", "cancel_average", "absorb"]
    omega = spread.translated((HERE.parent / "cancel.omg").read_text(), work)
    module = work / "Stabilizers.lean"
    module.write_text("\n".join([
        spread.geometry_imports(), spread.imports(), spread.geometry(), omega,
        spread.body(work), rounding.comparison(), proof,
        *(f"#print axioms Transported.{name}" for name in terms),
        *(f"#print axioms Inequality.Stabilizers.{name}" for name in names),
    ]))
    report = verify.run(["nice", "-n", "14", lean.with_name("lake"), "env", lean, "-j1",
                         "-R", work, module], cwd=spread.MATHLIB,
                        env=dict(os.environ, LEAN_PATH=str(work)))
    expected = [f"'Transported.{name}' does not depend on any axioms" for name in terms]
    expected.extend(
        f"'Inequality.Stabilizers.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")


if __name__ == "__main__":
    with TemporaryDirectory(dir=spread.ROOT / ".out") as directory:
        main(Path(directory))
