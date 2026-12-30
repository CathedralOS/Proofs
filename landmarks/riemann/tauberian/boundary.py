"""Recover the pinned linear and exponential regularity statements."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, MATHLIB, hypothesis, inputs, lines
from estimate.premises import premises


def regularity():
    path = "New/Reduction/Zeros/PrimeNumberTheorem"
    binders = lines(path, 36, 36).removeprefix("variable ")

    def claim(goal, name, first):
        source = lines(path, first, first + 1).replace("lemma ", "theorem ", 1)
        header = hypothesis(source, name).replace("rexp ", "Real.exp ")
        return f"def {goal} : Prop := ∀ {binders},\n    {header}"

    return "\n".join([
        "namespace Remainder\nopen New\nset_option linter.unusedVariables false",
        claim("Relative", "abs_primeRemainder_sub_le", 116),
        claim("Local", "abs_primeRemainder_exp_sub_le", 137),
        "end Remainder\n",
    ])


if __name__ == "__main__":
    print(regularity())
