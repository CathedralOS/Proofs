"""Measure the transported Cantor proof and Mathlib's proof of the same statement."""
import sys

from measure import ROOT, emit, measure

sys.path.insert(0, str(ROOT / "tools/correspondence"))
from landmarks import challenge_source, qualified_sources


def compare():
    lean, _ = qualified_sources("cantor")
    source = challenge_source("cantor", lean) + """
example {A : Type*} (rows : A → Set A) : ¬ Function.Surjective rows :=
  Function.cantor_surjective rows
"""
    return measure(source.encode(), ["OmegaProofs.Cantor.transportedCantor",
                                      "Function.cantor_surjective"], mathlib=True)


if __name__ == "__main__":
    sys.exit(emit(compare()))
