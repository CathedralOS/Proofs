"""Prove the weighted L-series identity from PrimeError at the pinned revision."""
from functools import cache
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from inputs import MATHLIB, ROOT
from inequality.check import excerpts
from reflection.factors.check import translated
from dependent import parse_omega
from translate import check_omega, pinned_tools
import verify


@cache
def fragments():
    source = excerpts(HERE / "sources",
                      "Lib/General/NumberTheory/ImaginaryQuadraticField",
                      "Lib/Analytic/EntireLFunction", "New/Reduction/Zeros/PrimeError")
    imports, rest = source.split("\n-- challenge\n")
    template, rest = rest.split("\n-- transform\n")
    transform, rest = rest.split("\n-- reference\n")
    reference, endpoint = rest.split("\n-- endpoint\n")
    return imports, template, transform, reference, endpoint


def challenge(transport):
    _, template, _, _, endpoint = fragments()
    real = (HERE / "Real.lean").read_text()
    if real.count(endpoint) != 1 or "\n" + endpoint + "\n" not in real:
        raise ValueError("The endpoint statement changed")
    imports, rest = template.split("\n-- transport\n")
    body, rest = rest.split("\n-- twist\n")
    proof, end = rest.split("\n-- real\n")
    return "\n".join([imports, transport, body, (HERE / "Twist.lean").read_text(), proof, real, end])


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
