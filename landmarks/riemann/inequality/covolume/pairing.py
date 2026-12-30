"""Gram estimates and basis extension from pinned grh-lean source excerpts."""
from pathlib import Path

from inputs import lines

HERE = Path(__file__).resolve().parent


def source():
    gaussian = "Lib/General/Analysis/GaussianIntegral"
    minor = "Lib/General/LinearAlgebra/MinorProducts"
    gram = "Lib/General/LinearAlgebra/GramDeterminant"
    hermitian = "Lib/General/LinearAlgebra/HermitianMatrices"
    return "\n\n".join([
        "import Divisibility",
        "import Mathlib.FieldTheory.IsAlgClosed.Classification",
        "import Mathlib.Analysis.Complex.Cardinality", "import Mathlib.Data.Nat.Factorization.Basic",

        "import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs",
        "import Mathlib.Analysis.CStarAlgebra.Matrix",
        "import Mathlib.Analysis.Complex.Polynomial.Basic",
        "import Mathlib.LinearAlgebra.Dimension.Constructions",
        "section", lines(gaussian, 33, 37), lines(gaussian, 56, 94),
        lines(minor, 238, 257), "end FischerInequality",
        lines(hermitian, 31, 69), "end PosSemidefDet",
        "open Module Submodule Real LinearMap Matrix Fintype\nopen scoped ComplexOrder",
        lines(gram, 26, 50),
        lines(gram, 95, 111).replace("formGram, mul_apply", "formGram, Matrix.mul_apply, Function.swap"),
        lines(gram, 125, 139), "end",
        lines("Lib/General/Geometry/GaloisCovers", 55, 99),
        *((HERE / f"{name}.lean").read_text() for name in
          ("Orbit", "Formula", "Heights", "Completion", "Volume", "Clearing")),
    ])
