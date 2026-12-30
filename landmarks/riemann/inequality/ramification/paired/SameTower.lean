import FromTower
import FromSelected
import PairBounds

namespace Inequality.Ramification.Arithmetic
open LinearMap Module Real Adic.Metrics
open New Quadratic.Level Quadratic.Level.Finite Definite Denominators Residues Contrast
open scoped Classical
open _root_.Inequality.Ramification.Symmetric Frames Localize Divisibility.Colength
attribute [local instance] Quadratic.Level.residueClass adelicStar reductionAction

theorem Realized.choose {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)]
    (h : Realized D hl) : TwoTwists D hl := by
  cases h with
  | @intro G T I _ _ _ _ _ _ _ _ u d a data series divided inside check =>
    refine .intro u d a data series (fun v => ?_) check
    by_cases hv : Adic.prime v ∈ d.rates.support
    · exact a.restrict v _ _ _ _ _ (inside v hv).2
    let W := d.system (gauge D hl)
    let ι := restriction (residue D) (chart D hl).translate
    let ρ := onSource D hl d.presentation
    have cleared (g : W.G) (ξ) (φ) (hp : φ ∈ a.common (a.γ ξ)) :=
      (clear_iff D hl d.rates (φ ∘ₗ ρ g ∘ₗ (toForms D hl).symm.toLinearMap)).mp
        (divided_columns D hl _ _ (divided g ξ φ hp))
    let _ : Module.Finite ℤ ((gauge D hl).comap ι.toAddMonoidHom) :=
      inferInstanceAs (Module.Finite ℤ (sourceLattice D hl))
    let _ : Module.Free ℤ ((gauge D hl).comap ι.toAddMonoidHom) :=
      inferInstanceAs (Module.Free ℤ (sourceLattice D hl))
    let outside := awayOfFrames D hl W u.family d.rates ι ρ
      (fun ξ => ↑(a.common (a.γ ξ))) (fun w _ => a.detectAt w)
      (fun g ξ φ hp => (cleared g ξ φ hp).1) (fun g ξ φ hp => (cleared g ξ φ hp).2)
    let _ : Finite W.G := inferInstanceAs (Finite G)
    exact a.at_unit v (sourceLattice D hl) W d.rates _ (raw _ _ d.presentation) outside hv

end Inequality.Ramification.Arithmetic

namespace Projection
open Inequality.Ramification.Arithmetic
open New Inequality Inequality.Ramification Quadratic.Level Quadratic.Level.Finite
  Residues Definite Denominators Module
attribute [local instance] Quadratic.Level.residueClass adelicStar Symmetric.reductionAction

set_option maxHeartbeats 1000000 in
theorem selectTower (cutoff : Parameters → ℝ) (h : TowerBounds cutoff) :
    SelectedBounds cutoff := by
  intro P D hl
  let _ := Quadratic.fields cutoff
  let _ := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  let K := residue D
  let a := Symmetric.chart D hl
  let _ := (Localize.source_free D hl).1
  let _ := (Localize.source_free D hl).2
  let inj := Residues.injective K a.translate
  let free := Localize.free_comap (restriction K a.translate).toAddMonoidHom inj (Localize.gauge D hl)
  let _ : Module.Finite ℤ (sourceLattice D hl) := free.1
  let _ : Module.Free ℤ (sourceLattice D hl) := free.2
  have bound := Denominators.count D hl (Grid.uniform D hl).choose_spec.1
    (Grid.uniform D hl).choose_spec.2
  have iso := (Symmetric.reduction D hl).norm_preserved (Symmetric.sourceAction D)
    (Symmetric.source_mass D hl)
  obtain ⟨dims, columns⟩ := Contrast.source D hl
  exact (h D hl bound iso inj dims (fun p => (columns p).1)).choose

end Projection

theorem Criterion.sameTower (inputs : ∃ cutoff, Projection.TowerBounds cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromSelected ⟨cutoff, Projection.selectTower cutoff estimates⟩
