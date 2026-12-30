import ClassAction
import ClassForms

noncomputable section
namespace Inequality.Ramification.Reduction
open Module

variable {H Z G : Type} [Group H] [Group Z] [CommGroup G] {L : Levels H}
  (R : Reduction L Z G) {n : ℕ} (ρ : Representation ℂ L.rational (Vec n))

def byScalar (z : Z) : End ℂ (L.forms ρ) where
  toFun f := ⟨fun g => f.val (g * R.scalar z), by
    intro a g k
    dsimp only
    have eq : a.val * g * k.val * R.scalar z = a.val * (g * R.scalar z) * k.val := by
      simp only [mul_assoc, (R.commute z k).eq]
    rw [eq]
    exact L.move ρ f _ _ _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem congruent {a b : Z} (h : R.reduce a = R.reduce b) :
    R.byScalar ρ a = R.byScalar ρ b := by
  obtain ⟨k, eq⟩ := (R.same_residue a b).mp h
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change f.val (g * R.scalar a) = f.val (g * R.scalar b)
  rw [eq, ← mul_assoc, L.invariant ρ f _ k]

def onForms : Representation ℂ G (L.forms ρ) where
  toFun u := R.byScalar ρ (R.lift u)
  map_one' := by
    rw [R.congruent ρ (a := R.lift 1) (b := 1) (by simp)]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change f.val (g * R.scalar 1) = f.val g
    simp
  map_mul' u v := by
    rw [R.congruent ρ (a := R.lift (u * v)) (b := R.lift u * R.lift v) (by simp)]
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext g
    change f.val (g * R.scalar (R.lift u * R.lift v)) =
      f.val (g * R.scalar (R.lift u) * R.scalar (R.lift v))
    rw [map_mul, mul_assoc]

theorem onForms_reduce (z : Z) : R.onForms ρ (R.reduce z) = R.byScalar ρ z :=
  R.congruent ρ (R.section_eq (R.reduce z))

variable {S : Type} [AddCommGroup S] [Module ℂ S] (e : S ≃ₗ[ℂ] L.forms ρ)

/-- Transport to the Hilbert space used for the estimates. -/
def onSource : Representation ℂ G S where
  toFun u := e.symm.conj (R.onForms ρ u)
  map_one' := by
    apply LinearMap.ext
    intro f
    simp [LinearEquiv.conj_apply_apply]
  map_mul' u v := by
    apply LinearMap.ext
    intro f
    simp [LinearEquiv.conj_apply_apply, End.mul_eq_comp]

def coordinates : let _ := R.action; Scalars G L.Points S := by
  let _ := R.action
  refine ⟨n, e.trans (L.evaluate ρ), R.free, R.onSource ρ e, ?_⟩
  intro u v c h
  change L.evaluate ρ (e (e.symm (R.onForms ρ u (e v)))) c = 0 at h
  rw [LinearEquiv.apply_symm_apply] at h
  exact L.reflect ρ (e v) (c.out * R.scalar (R.lift u)) h

end Inequality.Ramification.Reduction
end
