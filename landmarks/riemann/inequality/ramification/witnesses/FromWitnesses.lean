import TraceBridge

namespace Projection
open Inequality.Ramification.Arithmetic
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators Module Estimate
attribute [local instance] Quadratic.Level.residueClass adelicStar Symmetric.reductionAction

def WitnessBounds (cutoff : Parameters → ℝ) : Prop :=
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
    Witnesses D hl

theorem selectedOfWitnesses (cutoff : Parameters → ℝ) (h : WitnessBounds cutoff) :
    SelectedBounds cutoff := by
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
  exact (h D hl).selected

end Projection

theorem Criterion.fromWitnesses (inputs : ∃ cutoff, Projection.WitnessBounds cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromSelected ⟨cutoff, Projection.selectedOfWitnesses cutoff estimates⟩
