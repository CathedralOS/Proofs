import ArithmeticInputs
import FrameBudget
import GaugeSource
import StandardFrames
import FormBasis
import FromSource

namespace Projection
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators Module
attribute [local instance] Quadratic.Level.residueClass adelicStar

/-- A lift respecting the finite-place lattice, its signed-column
    estimates and Hecke data. The short basis is constructed below. -/
def ArithmeticEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    let L := standardLevel D hl
    let r := (Grid.uniform D hl).choose
    let _ := Grid.finite D hl
    let R := ((standard D).scaling (supported D) hl).reduction hl
    let K := residue D
    let _ := R.action
    let _ := Fintype.ofFinite L.Points
    let ρ := Symmetric.sourceAction D
    let a := R.coordinates ρ (L.realization ρ)
    Nat.card L.Points ≤ capacity D (r : O D) →
    (∀ u v, ‖a.translate u v‖ = ‖v‖) →
    Function.Injective (restriction K a.translate) →
    (D.N - 1) ^ D.f * Contrast.Rank K a =
      (D.N - 2) ^ D.f * finrank ℂ (L.Hilbert (Fintype.card (Weights.Index D))) →
    (∀ p : Contrast.Index K a,
      ‖restriction K a.translate (Contrast.basis K a p)‖ ^ 2 = (2 : ℝ) ^ D.f) →
      Inequality.Ramification.Arithmetic.Inputs K a (Localize.gauge D hl)

theorem sourceOfArithmetic (cutoff : Parameters → ℝ) (h : ArithmeticEstimates cutoff) :
    SourceEstimates cutoff := by
  intro P D hl L r grid R K action finitePoints ρ a bound iso inj
  let _ := Quadratic.fields cutoff
  have pos : 0 < finrank ℂ (L.Hilbert (Fintype.card (Weights.Index D))) := by
    rw [(L.realization ρ).finrank_eq]
    obtain ⟨_, _, _, positive, _⟩ := Symmetric.source_bounds D hl
    exact positive
  obtain ⟨dims, columns⟩ := Contrast.source D hl
  have lift := h D hl bound iso inj dims (fun p => (columns p).1)
  have frames := Pairing.frames D hl
  let v := Localize.gaugeSource D hl frames (FrameCost.width_le D hl)
    (FrameCost.frame_budget D hl 5 (by decide))
  exact Inequality.Ramification.Arithmetic.supply K a (Localize.gauge D hl)
    (Quadratic.Level.card D) hl pos lift v rfl rfl rfl

theorem arithmeticCost (cutoff : Parameters → ℝ) (h : ArithmeticEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  sourceCost cutoff (sourceOfArithmetic cutoff h)

end Projection

theorem Criterion.fromIntegralFrames (inputs : ∃ cutoff, Projection.ArithmeticEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromSource ⟨cutoff, Projection.sourceOfArithmetic cutoff estimates⟩
