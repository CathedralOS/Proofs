import FromForms
import SourceAction

namespace Projection
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

/-- Fix the coefficients before asking for estimates. The only choice
    left outside the quantifier over records is the cutoff. -/
def SourceEstimates (cutoff : Parameters → ℝ) : Prop :=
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
      Estimates D hl K (Quadratic.Level.card D) a (restriction K a.translate)
        (equations K a.translate)

theorem formsOfSource (cutoff : Parameters → ℝ) (h : SourceEstimates cutoff) :
    FormEstimates cutoff := by
  intro P D hl
  let _ : NeZero (Fintype.card (Weights.Index D)) := ⟨(Weights.index_pos D hl).ne'⟩
  exact .intro (Symmetric.sourceAction D) (Symmetric.source_mass D hl) (h D hl)

theorem sourceCost (cutoff : Parameters → ℝ) (h : SourceEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  formCost cutoff (formsOfSource cutoff h)

end Projection

theorem Criterion.fromSource (inputs : ∃ cutoff, Projection.SourceEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromForms ⟨cutoff, Projection.formsOfSource cutoff estimates⟩
