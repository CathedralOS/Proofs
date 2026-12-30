"""Recover the two remaining upper-bound hypotheses from pinned theorem headers."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import hypothesis, inputs, lines


def premises():
    reduction = "New/Reduction/OneSidedBound"
    integer = lines(reduction, 125, 128)
    difference = lines(reduction, 159, 160)
    # Normalize only the declaration keyword and the separator line break.
    integer = hypothesis(integer.replace("lemma ", "theorem ", 1),
                         "eventually_primeRemainder_natCast_le")
    difference = hypothesis(difference.replace("lemma ", "theorem ", 1)
                            .replace(" : primeRemainder", " :\n    primeRemainder", 1),
                            "primeRemainder_sub_primeRemainder_floor_le")
    return "\n\n".join([
        "section",
        lines("New/Reduction/Data/FieldsAndPlaces", 63, 80),
        # Only primality is used by the remainder. Take it directly from P.
        "instance : Fact P.d.Prime := ⟨P.d_prime⟩",
        "end New.Parameters\nend",
        "namespace New\nopen Filter\nset_option linter.unusedVariables false",
        "def IntegerEstimate : Prop := " + integer,
        "def FloorDifference : Prop := " + difference,
        "end New\n",
    ])


if __name__ == "__main__":
    print(inputs(), premises(), sep="\n")
