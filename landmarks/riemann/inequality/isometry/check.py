"""Project the full-source action using two finite-group error estimates."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from inequality.stabilizers import check as local
from inequality.spread import check as spread
from inequality.spread.rounding import check as rounding
from inputs import lines
from translate import check_omega, pinned_tools
import verify


def preliminaries():
    """Read the missing Hilbert–Schmidt lemmas between the two earlier extracts."""
    path = "New/Spanning/SecondMoment/FewTranslates"
    return "\n".join([
        "section\nnamespace New\nopen Module LinearMap Finset Complex\nopen scoped InnerProductSpace",
        "variable {S T : Type}",
        "  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]",
        "  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]",
        lines(path, 157, 192),
        lines(path, 205, 253).replace("End.mul_apply", "mul_apply_eq_comp"), "end New\nend\n",
    ])


def body(work):
    """Append after stabilizers.check.body(work)."""
    product = spread.translated((HERE / "product.omg").read_text(), work)
    names = ["Convolution", "Residual", "Trace", "Projection", "Bridge"]
    return "\n".join([preliminaries(), product, *((HERE / (name + ".lean")).read_text() for name in names)])


def controls(source, work):
    for name, before, after in [
        ("product_idempotent", "q, commute)", "q, square_p)"),
        ("product_idempotent", "q, square_p)", "q, square_q)"),
        ("product_symmetric", "p, fixed_q, fixed_p)", "p, fixed_p, fixed_q)"),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Expected exactly one occurrence of {before}")
        try:
            check_omega(source.replace(before, after), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted the altered proof of {name}")
    print("Omega rejected a missing commutation, a wrong square and swapped adjoints.", flush=True)


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=spread.MATHLIB).strip() != (
            spread.ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    names = ["Coefficients.contraction", "Translates.intertwine", "Translates.move",
             "Factor.defect", "Factor.average_bound", "Factor.prime",
             "both_projection", "near", "Data.localData", "enough", "comparison20"]
    terms = ["contract", "cancel_average", "absorb", "product_idempotent", "product_symmetric"]
    omega = spread.translated((HERE.parent / "cancel.omg").read_text(), work)
    module = work / "Isometry.lean"
    module.write_text("\n".join([
        spread.geometry_imports(), spread.imports(), spread.geometry(), omega,
        spread.body(work), rounding.comparison(), local.body(work), body(work),
        *(f"#print axioms Transported.{name}" for name in terms),
        *(f"#print axioms Inequality.Isometry.{name}" for name in names),
    ]))
    controls((HERE / "product.omg").read_text(), work)
    report = verify.run(["nice", "-n", "14", lean.with_name("lake"), "env", lean, "-j1",
                         "-R", work, module], cwd=spread.MATHLIB,
                        env=dict(os.environ, LEAN_PATH=str(work)))
    expected = [f"'Transported.{name}' does not depend on any axioms" for name in terms]
    expected.extend(
        f"'Inequality.Isometry.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")


if __name__ == "__main__":
    with TemporaryDirectory(dir=spread.ROOT / ".out") as directory:
        main(Path(directory))
