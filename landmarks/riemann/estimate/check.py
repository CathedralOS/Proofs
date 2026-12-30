"""Verify interpolation from the pinned integer estimate and floor error."""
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

    source = (HERE / "estimate.omg").read_text()
    proof = translated(source, work)
    for before, after in (
        ("scale(floor_power, mul(two, power), rounding)", "rounding"),
        ("expand(add(mul(two, C), K), slack, absorb)", "absorb"),
        ("integer,\n                scale", "gap,\n                scale"),
    ):
        try:
            check_omega(change(source, before, after), work)
        except ValueError as exc:
            if "declaration `interpolate`" in str(exc) and "ArgumentTypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega refused both missing multiplication steps and the wrong integer estimate.")

    check("Assumptions", inputs() + premises(), build=True)
    challenge = (HERE / "Estimate.lean").read_text()
    report = check("Estimate", "import Assumptions\n" + proof + challenge)
    expected = ["'Transported.interpolate' does not depend on any axioms",
                "'Estimate.oneSided' depends on axioms: [propext, Classical.choice, Quot.sound]"]
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")

    # A proof of monotonicity alone checks in both languages.
    head, _ = source.split("): le(actual, target) =")
    weak = head + "): (x: R) -> (y: R) -> le(x, y) -> le(mul(C, x), mul(C, y)) = scale;"
    weaker = translated(weak, work)
    check("Weaker", "import Init.Prelude\n" + weaker)
    check("WrongGoal", "import Assumptions\n" + weaker + challenge,
          refusal=("Type mismatch", "Transported.interpolate", "primeRemainder"))
    print("Lean refused the weaker proof at the one-sided estimate.")


if __name__ == "__main__":
    with TemporaryDirectory(dir=ROOT / ".out") as directory:
        main(Path(directory))
