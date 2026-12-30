"""Discharge the pinned floor bound, including the transport and challenge tests."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from premises import HERE, inputs, premises
from inputs import ROOT, MATHLIB
from criterion.check import change, translated
from translate import check_omega, pinned_tools
import verify


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    revision = verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip()
    if revision != (ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")

    def check(name, source, *, build=False, refusal=()):
        path = work / f"{name}.lean"
        path.write_text(source)
        out = ["-o", path.with_suffix(".olean")] if build else []
        report = verify.run([lean.with_name("lake"), "env", lean, "-j1", "-R", work, *out, path],
                            cwd=MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)),
                            expected=(1,) if refusal else (0,))
        if refusal and not all(part in report for part in refusal):
            raise RuntimeError(f"Unexpected refusal: {report}")
        return report

    source = (HERE / "floor.omg").read_text()
    proof = translated(source, work)
    for before, after in (
        ("charge, cost)", "charge, lower)"),
        ("gap, bound, lower)", "gap, bound, upper)"),
        ("cap, upper, positive)", "cap, lower, positive)"),
    ):
        try:
            check_omega(change(source, before, after), work)
        except ValueError as exc:
            if "declaration `floor_loss`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega refused the wrong logarithmic cost and swapped floor inequalities.")

    check("Assumptions", inputs() + premises(), build=True)
    challenge = (HERE / "Floor.lean").read_text()
    report = check("Floor", "import Assumptions\n" + proof + challenge)
    expected = ["'Transported.floor_loss' does not depend on any axioms",
                "'Estimate.floorDifference' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")

    # Isolating the average bound loses the gap and logarithmic cost.
    head, _ = source.split("): le(sub(mul(average, gap), charge), cap) =")
    weaker = translated(head + "): le(average, cap) = bound;", work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("WrongGoal", "import Assumptions\n" + weaker + challenge,
          refusal=("Type mismatch", "Transported.floor_loss", "cost"))
    print("Lean refused the average bound alone at the scaled floor difference.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
