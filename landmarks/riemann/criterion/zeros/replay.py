"""Reconstruct the analytic inputs to the zero criterion from the pinned source."""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from inputs import hypothesis, lines, ROOT, MATHLIB

ANALYTIC = "Lib/Analytic/"
PRIME = "New/Reduction/Zeros/PrimeError"
CRITERION = "New/Reduction/Zeros/Criterion"


def imports():
    return "\n".join("import Mathlib." + module for module in (
        "Algebra.Order.Chebyshev",
        "Analysis.Real.Pi.Bounds",
        "Analysis.Meromorphic.LogDeriv",
        "Analysis.Meromorphic.Complex",
        "Analysis.Meromorphic.IsolatedZeros",
        "NumberTheory.Harmonic.Bounds",
        "NumberTheory.LegendreSymbol.JacobiSymbol",
        "NumberTheory.ArithmeticFunction.Moebius",
        "NumberTheory.DirichletCharacter.GaussSum",
        "NumberTheory.ModularForms.JacobiTheta.Bounds",
        "Analysis.Complex.Hadamard",
        "Analysis.Complex.Liouville",
        "Analysis.Complex.RemovableSingularity",
        "Tactic.GRewrite.Elab",
    ))


def poles():
    entire = ANALYTIC + "EntireLFunction"
    landau = lines(ANALYTIC + "Landau", 33, 261)
    for old, new in (
        ("ofReal_integral_norm_eq_lintegral_enorm", "ofReal_integral_norm_eq_lintegral_eNorm"),
        ("enorm_tsum_le_tsum_enorm", "eNorm_tsum_le_tsum_eNorm"),
        ("has_fpower_series_dslope_fslope", "dslope_fslope"),
    ):
        landau = landau.replace(old, new)
    return "\n\n".join([
        "section",
        lines(entire, 34, 39),
        lines(entire, 70, 87),
        lines(entire, 162, 209),
        "end",
        "section", landau, "end",
        lines(PRIME, 32, 39),
        lines(PRIME, 145, 145),
        lines(PRIME, 176, 194),
        lines(PRIME, 358, 445),
    ])


def polya():
    body = lines(ANALYTIC + "PolyaVinogradov", 21, 205)
    return "\n\n".join([
        "section", lines(ANALYTIC + "ZeroSymmetry", 17, 46), "end",
        "section", body.replace(" one_apply]", " ArithmeticFunction.one_apply]"), "end",
    ])


def theta():
    body = lines(ANALYTIC + "DirichletTheta", 21, 527)
    return body.replace("simp [natCast_self]", "simp").replace(
        "h_fix.ge.trans_lt (inv_strictAnti₀ (by positivity) (by gcongr))",
        "h_fix.ge.trans_lt (inv_strictAnti₀ (mul_pos hb hu) (mul_lt_mul_of_pos_left hur hb))")


def twist():
    return "\n".join(["section", lines(ANALYTIC + "QuadraticTwist", 48, 837), "end"])


def criterion(transport):
    """Keep all binders and replace only the extraction of a vanishing order."""
    return "\n\n".join([
        transport,
        (HERE / "Orders.lean").read_text(),
        "section",
        lines(CRITERION, 29, 80),
        "  have h_entire := nonzero_of_residue hρ_ne_zero hρ_ne h_landau ψ",
        lines(CRITERION, 85, 91),
        "end",
        "theorem New.certifiedZeroCriterion : New.ZeroCriterion := "
        "@New.LFunction_ne_zero_of_primeRemainder_le",
    ])


def target():
    claim = hypothesis(lines(CRITERION, 37, 42), "New.LFunction_ne_zero_of_primeRemainder_le")
    return "\n".join(["namespace New", "open Filter Nat", "set_option linter.unusedVariables false",
                      "def ZeroCriterion : Prop := " + claim, "end New"])


def assembled(transport):
    """Append to a module with character proofs and New.ZeroCriterion. Prefix imports() first."""
    return "\n\n".join([poles(), polya(), theta(), twist(), criterion(transport)])
