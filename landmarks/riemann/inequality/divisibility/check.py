"""Check the single-translate index via integral matrices and prime-power divisibility."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from inequality import check as geometry
from translate import check_omega, pinned_tools
import verify


def body(work):
    """Append after inequality.check.geometry()."""
    proof = geometry.translated((HERE / "divisor.omg").read_text(), work)
    return "\n".join([proof, *((HERE / name).read_text()
                              for name in ("Local.lean", "Matrices.lean", "Single.lean"))])


def controls(source, work):
    for name, before, after in [
        ("divisor_bound", "one, sign, small)", "one, small, sign)"),
        ("divisor_bound", "divisor, bound,", "divisor, sign,"),
        ("divisor_bound", "unit(divisor)", "unit(cofactor)"),
        ("index_budget", "unit, count, budget)", "unit, sign, budget)"),
        ("index_budget", "full, retained, count)", "full, dimension, count)"),
        ("index_budget", "exchange(two, source, unit)", "exchange(source, two, unit)"),
    ]:
        if source.count(before) != 1:
            raise ValueError(f"Expected exactly one occurrence of {before}")
        try:
            check_omega(source.replace(before, after), work)
        except ValueError as exc:
            if f"declaration `{name}`" in str(exc) and "TypeMismatch" in str(exc):
                continue
            raise
        raise RuntimeError(f"Omega accepted replacing {before} with {after}")
    print("Omega rejected three changes to each of the divisor and budget proofs.", flush=True)


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=geometry.MATHLIB).strip() != (
            geometry.ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    names = ["Place.scalar_value", "Place.exponent_iff", "Place.normalize", "Place.divisor",
             "Place.Carries.blocks", "places", "Chain.integral", "Chain.matrix", "Data.total", "single",
             "Checks.nextFails", "Checks.family"]
    terms = ["divisor_bound", "index_budget"]
    module = work / "Divisibility.lean"
    module.write_text("\n".join([
        geometry.imports(), geometry.geometry(), body(work), (HERE / "Checks.lean").read_text(),
        *(f"#print axioms Transported.{name}" for name in terms),
        *(f"#print axioms Inequality.Divisibility.{name}" for name in names),
    ]))
    controls((HERE / "divisor.omg").read_text(), work)
    report = verify.run(["nice", "-n", "14", lean.with_name("lake"), "env", lean, "-j1",
                         "-R", work, module], cwd=geometry.MATHLIB,
                        env=dict(os.environ, LEAN_PATH=str(work)))
    expected = [f"'Transported.{name}' does not depend on any axioms" for name in terms]
    expected.extend(
        f"'Inequality.Divisibility.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        for name in names)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")


if __name__ == "__main__":
    with TemporaryDirectory(dir=geometry.ROOT / ".out") as directory:
        main(Path(directory))
