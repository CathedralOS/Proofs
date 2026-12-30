"""Pin the weighted PNT, the numerical data projection and the integer challenge."""
if __package__:
    from .premises import HERE, inputs, premises
else:
    from premises import HERE, inputs, premises
from inputs import hypothesis, lines


def scales():
    fields = "New/Reduction/Data/FieldsAndPlaces"
    data = "New/Reduction/Data/AdmissibleData"
    pnt = "New/Reduction/Zeros/PrimeNumberTheorem"
    main = "New/Reduction/MainInequality"
    reduction = "New/Reduction/OneSidedBound"

    def obligation(start, stop, name):
        header = lines(reduction, start, stop).replace("lemma ", "theorem ", 1)
        return hypothesis(header, name)

    def with_admissibility(header):
        binder = "∃ D : Data P,"
        if header.count(binder) != 1:
            raise ValueError("Expected one existential data witness")
        return header.replace(binder, "∃ D : Scales P, A P D ∧")

    exist = hypothesis(lines("New/Reduction/Data/Existence", 898, 906), "eventually_exists_data")
    star = hypothesis(lines(main, 87, 88), "star_inequality")
    total = lines("New/Reduction/PrimeSums", 179, 180).removesuffix(" := by")
    weighted = hypothesis(lines(pnt, 217, 218), "eventually_abs_primeRemainder_le")
    return "\n\n".join([
        "noncomputable section\nopen Real Filter Set New",
        "namespace New.Parameters\nvariable (P : Parameters) (s : ℕ)",
        lines(fields, 103, 104), lines(fields, 110, 110), "end New.Parameters",
        "namespace Estimate",
        # Retain the integer scales and rank constraints. Project the number-field
        # data to the number of b-places, using #aPlaces = towerDeg.
        "structure Scales (P : Parameters) where\n" + lines(data, 78, 95),
        lines(data, 99, 124), "  countB : ℕ",
        lines(data, 132, 132).replace("bPlaces.card", "countB"),
        "namespace Scales\nvariable {P : Parameters} (D : Scales P)",
        lines(data, 171, 175), lines(data, 188, 188), lines(data, 215, 215),
        "def countA : ℕ := towerDeg D.towerExp",
        "def f : ℕ := D.countA * P.q₀.totient",
        "def totalRemainder : ℝ :=\n" +
        total.replace("#D.aPlaces", "D.countA").replace("#D.bPlaces", "D.countB"),
        "end Scales",
        "abbrev Admissible := (P : Parameters) → Scales P → Prop",
        "set_option linter.unusedVariables false",
        "def Existence (A : Admissible) : Prop := " + with_admissibility(exist),
        "def Star (A : Admissible) : Prop := " +
        star.replace("(D : Data P)", "(D : Scales P) (_ : A P D)"),
        "def WeightedPNT : Prop := ∀ " + lines(pnt, 36, 36).removeprefix("variable ") +
        ",\n    " + weighted,
        "def Exponential : Prop := " + obligation(95, 98, "eventually_abs_primeRemainder_exp_le"),
        "def Available (A : Admissible) : Prop := " +
        with_admissibility(obligation(74, 76, "eventually_exists_data_scales")),
        "def RemainderBound (A : Admissible) : Prop := " +
        obligation(33, 35, "Data.primeRemainder_le").replace("(D : Data P)",
                                                             "(D : Scales P) (_ : A P D)"),
        "end Estimate\nend\n",
    ])


if __name__ == "__main__":
    print(inputs(), premises(), scales(), sep="\n")
