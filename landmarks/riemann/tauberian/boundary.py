"""Expose the three Lean fragments emitted in one Omega scan."""
from functools import cache
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, MATHLIB, inputs
from estimate.premises import premises
from inequality.check import excerpts


@cache
def sources():
    analytic = "Lib/Analytic/PrimeNumberTheorem/"
    zeros = "New/Reduction/Zeros/"
    stream = excerpts(HERE / "sources", zeros + "PrimeNumberTheorem", zeros + "PrimeError",
                      analytic + "Tauberian", analytic + "LFunctionGrowth", analytic + "ZeroFreeRegion")
    proofs, headers = stream.split("\n-- regularity\n")
    regularity, targets = headers.split("\n-- analytic\n")
    return proofs, regularity, targets


if __name__ == "__main__":
    _, regularity, targets = sources()
    print(regularity, targets, sep="\n")
