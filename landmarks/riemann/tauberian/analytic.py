"""Recover the exact analytic statements used to prove the weighted PNT."""
if __package__:
    from .boundary import lines, hypothesis
else:
    from boundary import lines, hypothesis


TAUBER = "Lib/Analytic/PrimeNumberTheorem/Tauberian"
GROWTH = "Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth"
ZERO = "Lib/Analytic/PrimeNumberTheorem/ZeroFreeRegion"


def replay():
    # Replace each upstream module import with its checked local dependencies.
    # Each outer section keeps the original namespace openings local.
    parts = []
    for module, end in ((TAUBER, 378), (GROWTH, 388), (ZERO, 205)):
        body = lines(module, 2, end)
        if not body.rstrip().endswith(("end New", "end")):
            raise ValueError(f"Unexpected end of {module}")
        if module == ZERO:
            body = "open scoped Classical\n" + body
        parts.extend(["section", body, "end"])
    return "\n".join(parts)


def analytic():
    prime = "New/Reduction/Zeros/PrimeError"
    pnt = "New/Reduction/Zeros/PrimeNumberTheorem"
    binders = lines(pnt, 36, 36).removeprefix("variable ")

    def error(name, first, last):
        header = lines(prime, first, last).replace("lemma ", "theorem ", 1)
        return f"∀ {binders},\n    " + hypothesis(header, name)

    region = lines(pnt, 178, 181).split(" : ", 1)[1].removesuffix(" := by")
    return "\n\n".join([
        "namespace Remainder\nopen Complex New Set Filter MeasureTheory\nopen scoped Real Nat",
        "set_option linter.unusedVariables false",
        "def CharacterRegion : Prop := ∀ " + lines(ZERO, 27, 27).removeprefix("variable ") +
        ",\n    " + hypothesis(lines(ZERO, 196, 198), "eventually_norm_logDeriv_entireL_le"),
        "def Transform : Prop := " + error("integral_primeRemainder", 293, 295),
        "def RealAtOne : Prop := " + error("ofReal_re_logDerivMean_one", 335, 336),
        "def MeanRegion : Prop := ∀ " + binders + ",\n    " + region,
        "def Tauberian : Prop := ∀ {R : ℝ → ℝ} {F : ℂ → ℂ} {L : ℝ},\n    " +
        hypothesis(lines(TAUBER, 319, 325), "eventually_abs_le_inv_pow_of_transform"),
        "end Remainder\n",
    ])


if __name__ == "__main__":
    print(analytic())
