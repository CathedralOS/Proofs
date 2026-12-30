import ChosenTower

namespace Projection
open Inequality.Ramification.Arithmetic
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators Module Estimate
attribute [local instance] Quadratic.Level.residueClass adelicStar Symmetric.reductionAction

/-- No choice of basis, exponent or finite subset of twists is required
    of the caller. The auxiliary data specify which twist to use. -/
def SelectedBounds (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    let _ := Grid.finite D hl
    let _ := Fintype.ofFinite (standardLevel D hl).Points
    let K := residue D
    let a := Symmetric.chart D hl
    letI := (Localize.source_free D hl).1
    letI := (Localize.source_free D hl).2
    let free := Localize.free_comap (restriction K a.translate).toAddMonoidHom
      (Residues.injective K a.translate) (Localize.gauge D hl)
    letI : Module.Finite ℤ (sourceLattice D hl) := free.1
    letI : Module.Free ℤ (sourceLattice D hl) := free.2
    TwoTwists D hl

theorem pairCost (cutoff : Parameters → ℝ) (h : SelectedBounds cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ Adaptive.coefficient * (D.f * D.a * D.logB ^ 4) := by
  intro P D hl
  let _ := Quadratic.fields cutoff
  let _ := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  let K := residue D
  let a := Symmetric.chart D hl
  let _ := (Localize.source_free D hl).1
  let _ := (Localize.source_free D hl).2
  let free := Localize.free_comap (restriction K a.translate).toAddMonoidHom
    (Residues.injective K a.translate) (Localize.gauge D hl)
  let _ : Module.Finite ℤ (sourceLattice D hl) := free.1
  let _ : Module.Free ℤ (sourceLattice D hl) := free.2
  exact (h D hl).cost

theorem selectedRemainder (cutoff : Parameters → ℝ) (h : SelectedBounds cutoff) :
    Estimate.Star (large (@Projection.Realized (Quadratic.fields cutoff))) := by
  let _ := Quadratic.fields cutoff
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  exact (pairCost cutoff h D hL).trans
    ((mul_le_mul_of_nonneg_right (show Adaptive.coefficient ≤ D.logB by unfold Adaptive.coefficient; linarith)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring))

end Projection

theorem Criterion.fromSelected (inputs : ∃ cutoff, Projection.SelectedBounds cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied))
    (Projection.selectedRemainder cutoff estimates)
