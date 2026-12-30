"""Compare the sharpened integer choice to the original moment comparison."""
import os
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))
from inequality.spread import check as spread
from translate import pinned_tools
import verify


def comparison():
    """Append in the same module as spread.body and the translated cancellation term."""
    return "\n".join((HERE / name).read_text() for name in ("Selection.lean", "Comparison.lean"))


def signature(source, coefficient):
    _, rest = source.split(f"theorem comparison{coefficient} ")
    header, _ = rest.split(" := by", 1)
    end = f"r ≤ {coefficient} * (L * e)"
    if not header.endswith(end):
        raise ValueError(f"Expected conclusion {end}")
    return header.removesuffix(end)


def main(work):
    lean = pinned_tools()
    verify.lean_toolchain()
    if verify.run(["git", "rev-parse", "HEAD"], cwd=spread.MATHLIB).strip() != (
            spread.ROOT / "mathlib-revision").read_text().strip():
        raise ValueError("Expected the pinned Mathlib checkout")
    old, new = spread.comparison(), comparison()
    if signature(old, 21) != signature(new, 20):
        raise ValueError("The assumptions differ from comparison21")
    print("The two comparisons have identical hypotheses.", flush=True)
    terms = ["contract", "cancel_average"]
    names = ["roundedEnough", "budget20Fails", "budget20", "budget19Fails", "comparison21",
             "comparison20"]
    omega = spread.translated((spread.HERE.parent / "cancel.omg").read_text(), work)
    module = work / "Rounding.lean"
    module.write_text("\n".join([
        spread.geometry_imports(), spread.imports(), spread.geometry(), omega,
        spread.body(work), old, new,
        *(f"#print axioms Transported.{name}" for name in terms),
        *(f"#print axioms Inequality.Spread.{name}" for name in names),
    ]))
    report = verify.run(["nice", "-n", "14", lean.with_name("lake"), "env", lean, "-j1",
                         "-R", work, module], cwd=spread.MATHLIB, env=dict(os.environ, LEAN_PATH=str(work)))
    expected = [f"'Transported.{name}' does not depend on any axioms" for name in terms]
    expected.extend(f"'Inequality.Spread.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    for name in names)
    if not set(expected).issubset(report.splitlines()):
        raise RuntimeError(report)
    print(*expected, sep="\n")


if __name__ == "__main__":
    with TemporaryDirectory(dir=spread.ROOT / ".out") as directory:
        main(Path(directory))
