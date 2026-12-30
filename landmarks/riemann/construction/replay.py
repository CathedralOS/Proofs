"""Assemble numeric and finite group parts of the pinned availability proof."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "criterion"))
from inputs import ROOT, MATHLIB, lines

EXISTS = "New/Reduction/Data/Existence"
FIELDS = "New/Reduction/Data/FieldsAndPlaces"
ADMISSIBLE = "New/Reduction/Data/AdmissibleData"


def imports():
    return "\n".join("import Mathlib." + path for path in (
        "Combinatorics.Additive.AP.Three.Behrend",
        "RingTheory.ZMod.UnitsCyclic",
        "Analysis.Complex.ExponentialBounds",
        "Tactic.Bound",
        "NumberTheory.SumTwoSquares",
        "Data.Fintype.Pigeonhole",
        "NumberTheory.Chebyshev",
        "NumberTheory.Multiplicity",
        "Dynamics.Newton",
        "Analysis.Real.Pi.Bounds",
    ))


def windows():
    source = lines("Lib/Analytic/Primes", 30, 453)
    source = source.replace("((Finset.hasSum_iff_compl _).1",
        "(s := {n | n ∉ Finset.range ⌈rexp U⌉₊}) (z := z)\n"
        "        ((Finset.hasSum_iff_compl (Finset.range ⌈rexp U⌉₊)).1")
    return "section\nopen scoped Classical\n" + source + "\nend"


def sparse():
    source = "\n\n".join([
        "noncomputable section\nopen ZMod\nnamespace New",
        lines("Lib/General/NumberTheory/ImaginaryQuadraticField", 435, 479),
        "namespace Parameters\nvariable (P : Parameters) (s : ℕ)",
        lines(FIELDS, 89, 100), lines(FIELDS, 106, 107), lines(FIELDS, 112, 114),
        lines(FIELDS, 173, 186),
        "abbrev Φ := (ZMod (P.q₁ s))ˣ",
        "def placeMulEquiv : P.Φ s ≃* (ZMod (P.q₁ s))ˣ := MulEquiv.refl _",
        lines(FIELDS, 287, 293), "variable {P s}", lines(FIELDS, 393, 394), lines(FIELDS, 406, 420),
        "end Parameters\nend New",
        lines(ADMISSIBLE, 58, 62),
        "namespace New\nopen Finset Behrend Real Filter NeZero",
        lines(EXISTS, 57, 270),
        lines(EXISTS, 368, 506),
        "end New\nend",
    ])


    return (source.replace("coe_int_isUnit_iff_isCoprime", "isUnit_intCast_iff_isCoprime")
            .replace("Nat.prime_two v (by omega) (by omega) a", "Nat.prime_two v (by omega) a")
            .replace("by simpa [card_image_of_injOn (map_injOn.mono h_digit)] using hk",
                     "by rw [card_image_of_injOn (map_injOn.mono (fun _ hv ↦ h_digit _ hv))]; simpa using hk"))


def large():
    body = lines(EXISTS, 621, 727)
    body = (body.replace("P.constantBound", "C.bound P")
            .replace("classNumber P.K", "C.classes P")
            .replace("Parameters.IsLargeScale (P : Parameters)", "Parameters.IsLargeScale (P : Parameters) (C : Construction.Context)")
            .replace("exists_eventually_isLargeScale (P : Parameters)", "exists_eventually_isLargeScale (P : Parameters) (C : Construction.Context)")
            .replace("variable {P : Parameters}", "variable {P : Parameters} {C : Construction.Context}")
            .replace("P.IsLargeScale n", "P.IsLargeScale C n"))
    level = lines(ADMISSIBLE, 67, 69).replace("Core.numInfPlaces (P.E s)", "Fintype.card (P.Φ s)")
    proof = lines(ADMISSIBLE, 338, 344) + "\n" + lines(ADMISSIBLE, 347, 358)
    proof = proof.replace("    P.logLevelMin s", "    (h_rootDiscr : R ∈ Icc (1 : ℝ) (P.q₁ s * P.d : ℕ)) :\n    P.logLevelMin R s")
    proof = proof.replace("exp L) :\n    (h_rootDiscr", "exp L)\n    (h_rootDiscr")
    def root(text):
        return text.replace("(P : Parameters)", "(P : Parameters) (R : ℝ)").replace("rootDiscr (P.E s)", "R")
    return "\n\n".join([
        "noncomputable section\nopen New Real Set Filter",
        (HERE / "Context.lean").read_text(),
        root(level),
        "namespace New", body, lines(EXISTS, 287, 304),
        lines(EXISTS, 533, 543), lines(ADMISSIBLE, 300, 329), root(proof),
        "end New\nend"
    ])


def levels():
    source = (HERE / "Levels.lean").read_text()
    return source.replace("  -- Insert the h + 1 disjoint windows.",
                          lines(EXISTS, 319, 331).replace("classNumber P.K", "h"))


def construction():
    source = (HERE / "Construction.lean").read_text()
    ranks = (lines(EXISTS, 827, 869)
             .replace("hm, hr, -, hr_upper", "hm, hr, hm_upper, hr_upper")
             .replace("hs_eq⟩, -, hs", "hs_eq⟩, hr_pow, hs")
             .replace("hb_eq, hL, -", "hb_eq, hL, h_log_log_lower, h_log_log_upper")
             .replace("classNumber P.K", "C.classes P"))
    return source.replace("  -- Insert the rank, sparsity, and prime-window estimates.",
                          ranks + "\n" + lines(EXISTS, 874, 874))


def assembled(transport):
    """Append after the analytic and scale definitions. Include imports() at the top."""
    return "\n\n".join([transport, windows(), sparse(), large(), levels(), construction()])
