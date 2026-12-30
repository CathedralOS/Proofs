"""Prove the weighted L-series identity from PrimeError at the pinned revision."""
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from inputs import MATHLIB, ROOT, lines
from reflection.factors.check import translated
from dependent import parse_omega
from translate import check_omega, pinned_tools
import verify


def challenge(transport):
    field = "Lib/General/NumberTheory/ImaginaryQuadraticField"
    entire = "Lib/Analytic/EntireLFunction"
    prime = "New/Reduction/Zeros/PrimeError"
    real = (HERE / "Real.lean").read_text()
    if lines(prime, 335, 336) not in real:
        raise ValueError("The endpoint statement changed")
    return "\n\n".join([
        "import Mathlib.NumberTheory.LSeries.PrimesInAP",
        "import Mathlib.NumberTheory.LegendreSymbol.Basic",
        "import Lean.Util.FoldConsts",
        transport,
        "noncomputable section\nopen scoped Classical",
        lines(field, 46, 69),
        "end Characters\nend New\nend",
        lines(prime, 32, 66),
        "open scoped Classical", "section Characters",
        lines(entire, 39, 52),
        "variable [NeZero N] {s : ℂ}",
        lines(entire, 123, 138),
        # Both open namespaces provide notation for the same function.
        lines(entire, 140, 160).replace("Λ n", "vonMangoldt n"),
        "end Characters\nsection Analytic\nvariable [NeZero q]",
        lines(prime, 170, 174),
        "end Analytic\nvariable {d q}",
        (HERE / "Twist.lean").read_text(),
        lines(prime, 260, 271),
        "    exact weighted_average n",
        lines(prime, 276, 289),
        real,
        "end New\nend",
    ])


def controls(source, work):
    for name, step, wrong in [
        ("negative_value", "positive, negative)", "negative, positive)"),
        ("exclude_fixed", "fixed, value)", "value, fixed)"),
        ("contrast", "swap(a, m, b)", "swap(a, b, m)"),
        ("term", "point(b, m, a(i)", "point(m, b, a(i)"),
        ("weighted_contrast", "a, t, b, m, twist)", "t, a, b, m, twist)"),
    ]:
        if source.count(step) != 1:
            raise ValueError(f"Expected one {step}")
        try:
            check_omega(source.replace(step, wrong), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted the mutation of {name}")
    print("Omega rejected five altered proof steps.")


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    pin = (ROOT / "mathlib-revision").read_text().strip()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=MATHLIB).strip() != pin:
        raise ValueError("Expected the pinned Mathlib checkout")
    source = (HERE / "twist.omg").read_text()
    transport = translated(source, work)
    controls(source, work)
    names = ["Transported." + row.signature.name for row in parse_omega(source)]
    concrete = ["New.common_witness", "New.quadTwist_ne_one", "New.weighted_average",
                "New.LSeries_lambdaKResidueClass_eq_add_logDerivMean", "New.ofReal_re_logDerivMean_one",
                "TwistControls.needOdd", "TwistControls.needCoprime"]
    module = work / "Challenge.lean"
    module.write_text("\n".join([
        challenge(transport),
        (HERE / "Controls.lean").read_text(),
        *(f"#print axioms {name}" for name in names + concrete),
    ]))
    report = verify.run([lean.with_name("lake"), "env", lean, "-j1", module], cwd=MATHLIB)
    expected = [f"'{name}' does not depend on any axioms" for name in names]
    expected.extend(f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in concrete)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(report, end="")


if __name__ == "__main__":
    with TemporaryDirectory() as temp:
        main(Path(temp))
