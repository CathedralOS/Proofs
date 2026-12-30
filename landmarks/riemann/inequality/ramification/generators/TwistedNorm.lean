import TwistedMass

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Levels Residues

variable [Fintype (standardLevel D hl).Points]
abbrev NormSpace := (standardLevel D hl).Hilbert (Fintype.card (Index D))

def twisted (σ : ℂ ≃+* ℂ) : SourceForms D hl →+ NormSpace D hl where
  toFun f := WithLp.toLp 2 (fun p => σ (f.val p.1.out p.2))
  map_add' f g := by ext p; exact map_add σ _ _
  map_zero' := by ext p; exact map_zero σ

theorem twisted_sq (σ : ℂ ≃+* ℂ) (f : SourceForms D hl) :
    ‖twisted D hl σ f‖ ^ 2 =
      ∑ c : (standardLevel D hl).Points, mass (σ ∘ f.val c.out) := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

omit [Fintype (standardLevel D hl).Points] in
theorem change_point (σ : ℂ ≃+* ℂ) (f : SourceForms D hl) (g : Ambient D) :
    mass (σ ∘ f.val g) =
      mass (σ ∘ f.val ((standardLevel D hl).point g).out) := by
  rw [(standardLevel D hl).recover (sourceAction D) f g]
  exact twist_action D hl σ ((standardLevel D hl).multiplier g) _

theorem section_sq (σ : ℂ ≃+* ℂ) (f : SourceForms D hl) {r : ℕ}
    (R : Representatives (standard D) hl (r : O D)) :
    ‖twisted D hl σ f‖ ^ 2 =
      ∑ c, mass (σ ∘ sectionEval D hl R f c) := by
  rw [twisted_sq]
  refine sum_congr rfl (fun c _ => ?_)
  change _ = mass (σ ∘ f.val (R.rep c))
  rw [change_point D hl σ f (R.rep c), R.projection]

theorem twisted_isometry (σ : ℂ ≃+* ℂ) (f : SourceForms D hl) (u : UnitsAt (residue D)) :
    let R := ((standard D).scaling (supported D) hl).reduction hl
    ‖twisted D hl σ (R.onForms (sourceAction D) u f)‖ = ‖twisted D hl σ f‖ := by
  intro R
  let _ := R.action
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [twisted_sq, twisted_sq]
  apply Fintype.sum_equiv (MulAction.toPerm u : Equiv.Perm (standardLevel D hl).Points)
  intro c
  exact change_point D hl σ f (c.out * R.scalar (R.lift u))

end Inequality.Ramification.Symmetric
end
