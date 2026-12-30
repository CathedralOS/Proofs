"""Pinned finite-group argument for the dimension of one inverse image."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "criterion"))
from inputs import lines, ROOT, MATHLIB


def imports():
    return "\n".join([
        "import Mathlib.Analysis.InnerProductSpace.Trace",
        "import Mathlib.Analysis.InnerProductSpace.Adjoint",
        "import Mathlib.RepresentationTheory.Basic",
        "import Mathlib.Analysis.SpecialFunctions.Log.Basic",
        "",
    ])


def moments():
    src = "New/Spanning/SecondMoment/"
    few = src + "FewTranslates"
    pos = src + "PositiveType"
    return "\n\n".join([
        "section\nopen scoped InnerProductSpace\nopen Finset Complex Fintype",
        lines(pos, 32, 46), "end New\nend",
        "section",
        lines(few, 26, 89), lines(few, 98, 152),
        lines(few, 255, 400),
        "end FewTranslates\nend New\nend\n",
    ])


if __name__ == "__main__":
    print(imports(), moments(), sep="\n")
