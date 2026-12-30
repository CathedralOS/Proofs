"""Supply the pinned Omega extracts to the Lean zero criterion replay."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from inputs import ROOT, MATHLIB
from inequality.check import excerpts


@cache
def _fragments():
    analytic = "Lib/Analytic/"
    zeros = "New/Reduction/Zeros/"
    source = excerpts(HERE / "sources",
                      analytic + "EntireLFunction", analytic + "Landau", zeros + "PrimeError",
                      analytic + "ZeroSymmetry", analytic + "PolyaVinogradov", analytic + "DirichletTheta",
                      analytic + "QuadraticTwist", zeros + "Criterion", work_budget=16_000_000)
    prelude, rest = source.split("\n-- proofs\n")
    proofs, rest = rest.split("\n-- criterion\n")
    conclusion, goal = rest.split("\n-- target\n")
    return prelude, proofs, conclusion, goal


def imports():
    return _fragments()[0]


def target():
    return _fragments()[3]


def assembled(transport):
    _, proofs, conclusion, _ = _fragments()
    return "\n\n".join([proofs, transport, (HERE / "Orders.lean").read_text(), conclusion])
