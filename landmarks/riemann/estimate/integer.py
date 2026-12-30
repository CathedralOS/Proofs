"""Check the weighted error transport and the conditional integer estimate."""
import os
from pathlib import Path
from tempfile import TemporaryDirectory

from premises import HERE, inputs, premises, scales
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

    source = (HERE / "integer.omg").read_text()
    proof = translated(source, work)
    for before, after in (
        ("first, second)", "first, third)"),
        ("third, positive)", "third, upper)"),
        ("factor, upper)", "factor, positive)"),
    ):
        try:
            check_omega(change(source, before, after), work)
        except ValueError as exc:
            if "declaration `weighted_sum`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega refused the wrong error term and two swapped sign conditions.")

    check("Projected", inputs() + premises() + scales(), build=True)
    challenge = (HERE / "Integer.lean").read_text()
    report = check("Integer", "import Projected\n" + proof + challenge, build=True)
    expected = ["'Transported.weighted_sum' does not depend on any axioms",
                "'Estimate.integer' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")

    # Different admissibility predicates cannot supply the same witnesses.
    check("Unrelated", """import Integer
open Estimate
example {A B : Admissible} (data : Existence A) (bound : Star B) (pnt : WeightedPNT) :
    New.IntegerEstimate := integer data bound pnt
""", refusal=("Type mismatch", "bound", "totalRemainder", " B ", " A "))
    print("Lean refused an inequality on an unrelated family of data.")

    head, _ = source.split("): le(actual, add(add(M, Q), mul(L, U))) =")
    weaker = translated(head + "): le(actual, add(add(main, direct), mul(weight, correction))) = initial;",
                        work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("WrongGoal", "import Projected\n" + weaker + challenge,
          refusal=("Type mismatch", "Transported.weighted_sum", "M + Q"))
    print("Lean refused returning the unscaled estimate unchanged.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
