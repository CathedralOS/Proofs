import ClassReps

noncomputable section
namespace Inequality.Ramification.Levels
open Module

variable {H : Type} [Group H] (L : Levels H) {n : ℕ}
  (ρ : Representation ℂ L.rational (Vec n))

/-- Rational covariance on the left and invariance at the level on the right. -/
def forms : Submodule ℂ (H → Vec n) where
  carrier := {f | ∀ (a : L.rational) (g : H) (k : L.level),
    f (a.val * g * k.val) = ρ a (f g)}
  zero_mem' := by intro a g k; simp
  add_mem' {f h} hf hh := by
    intro a g k
    simp only [Pi.add_apply, map_add, hf a g k, hh a g k]
  smul_mem' c f hf := by
    intro a g k
    simp only [Pi.smul_apply, map_smul, hf a g k]

theorem move (f : L.forms ρ) (a : L.rational) (g : H) (k : L.level) :
    f.val (a.val * g * k.val) = ρ a (f.val g) := f.property a g k

theorem invariant (f : L.forms ρ) (g : H) (k : L.level) :
    f.val (g * k.val) = f.val g := by
  simpa using L.move ρ f 1 g k

/-- Recover the form using only its values at representatives. -/
def extend (values : L.Points → Vec n) : L.forms ρ :=
  ⟨fun g => ρ (L.multiplier g) (values (L.point g)), by
    intro a g k
    dsimp only
    rw [L.multiplier_move, map_mul, End.mul_eq_comp, LinearMap.comp_apply,
      point, DoubleCoset.mk_mul_mem, DoubleCoset.mk_mem_mul]⟩

theorem recover (f : L.forms ρ) (g : H) :
    f.val g = ρ (L.multiplier g) (f.val (L.point g).out) := by
  obtain ⟨k, eq⟩ := L.factor g
  exact (congrArg f.val eq).trans (L.move ρ f _ _ k)

def evaluate : L.forms ρ ≃ₗ[ℂ] (L.Points → Vec n) where
  toFun f c := f.val c.out
  invFun := L.extend ρ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := Subtype.ext (funext fun g => (L.recover ρ f g).symm)
  right_inv values := by
    funext c
    change ρ (L.multiplier c.out) (values (L.point c.out)) = values c
    simp

/-- The rational representation is invertible, so vanishing at any
    point of a class forces vanishing at the chosen representative. -/
theorem reflect (f : L.forms ρ) (g : H) (zero : f.val g = 0) :
    L.evaluate ρ f (L.point g) = 0 := by
  change f.val (L.point g).out = 0
  rw [L.recover ρ f g] at zero
  have h := congrArg (ρ (L.multiplier g)⁻¹) zero
  simpa only [← LinearMap.comp_apply, ← End.mul_eq_comp, ← map_mul, inv_mul_cancel,
    map_one, one_apply_eq_self, map_zero] using h

end Inequality.Ramification.Levels
end
