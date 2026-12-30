"""Assemble definitions and two hypotheses from Git blobs at the repository pins."""
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
MATHLIB = ROOT / ".out/upstream/mathlib4"
sys.path.insert(0, str(HERE.parent))
from baseline import PIN, REPO


def lines(path, first, last, *, mathlib=False):
    repo = MATHLIB if mathlib else REPO
    revision = (ROOT / "mathlib-revision").read_text().strip() if mathlib else PIN
    prefix = "Mathlib/NumberTheory/" if mathlib else "grh/src/"
    text = subprocess.check_output(["git", "show", f"{revision}:{prefix}{path}.lean"], cwd=repo)
    return "\n".join(text.decode().splitlines()[first - 1:last])


def hypothesis(source, name):
    # Preserve every binder, including instance arguments. Delete only the
    # theorem name and change the telescope-result separator into a comma.
    start = f"theorem {name} "
    if not source.startswith(start) or not source.endswith(" := by"):
        raise ValueError(f"Unexpected theorem header for {name}")
    binders, result = source.removeprefix(start).removesuffix(" := by").split(" :\n")
    return f"∀ {binders},\n{result}"


def inputs():
    field = "Lib/General/NumberTheory/ImaginaryQuadraticField"
    estimate = hypothesis(lines("New/Reduction/OneSidedBound", 200, 202),
                          "eventually_primeRemainder_le_rpow")
    criterion = hypothesis(lines("New/Reduction/Zeros/Criterion", 37, 42),
                           "New.LFunction_ne_zero_of_primeRemainder_le")
    return "\n\n".join([
        "import Mathlib.NumberTheory.LSeries.Nonvanishing",
        "import Mathlib.FieldTheory.Finite.Basic",
        "import Mathlib.Algebra.Group.EvenFunction",
        "import Mathlib.NumberTheory.LegendreSymbol.ZModChar",
        # Reuse the two exact definitions without requiring uncached modules.
        lines("LegendreSymbol/QuadraticChar/Basic", 33, 124, mathlib=True),
        "end quadraticChar",
        lines("LSeries/PrimesInAP", 79, 89, mathlib=True),
        "end ArithmeticFunction.vonMangoldt",
        lines("MulChar/Duality", 34, 38, mathlib=True),
        "end MulChar",
        lines("DirichletCharacter/Orthogonality", 26, 30, mathlib=True),
        "end DirichletCharacter",
        "noncomputable section\nopen scoped Classical",
        lines(field, 46, 58), lines(field, 62, 69),
        "end Characters\nend New\nend",
        lines("New/Reduction/Zeros/PrimeError", 32, 66),
        "end New\nend",
        "namespace New\nopen Filter Nat\nset_option linter.unusedVariables false",
        "def OneSided : Prop := " + estimate,
        "def ZeroCriterion : Prop := " + criterion,
        "end New\n",
    ])


if __name__ == "__main__":
    print(inputs())
