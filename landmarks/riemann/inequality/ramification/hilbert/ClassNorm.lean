import ClassCut
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
namespace Inequality.Ramification.Levels
open Module

variable {H : Type} [Group H] (L : Levels H) {n : ℕ}
    (ρ : Representation ℂ L.rational (Vec n))

abbrev Hilbert (n : ℕ) := EuclideanSpace ℂ (L.Points × Fin n)

def curry : (L.Points × Fin n → ℂ) ≃ₗ[ℂ] (L.Points → Vec n) where
  toFun v c i := v (c, i)
  invFun v p := v p.1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype L.Points]

def realization : L.Hilbert n ≃ₗ[ℂ] L.forms ρ :=
  ((EuclideanSpace.equiv (L.Points × Fin n) ℂ).toLinearEquiv.trans L.curry).trans
    (L.evaluate ρ).symm

omit [Fintype L.Points] in
theorem values (v : L.Hilbert n) (c : L.Points) (i : Fin n) :
    (L.realization ρ v).val c.out i = v (c, i) := by
  change L.evaluate ρ (L.realization ρ v) c i = _
  unfold realization
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

def mass (v : Vec n) : ℝ := ∑ i, ‖v i‖ ^ 2

def PreservesMass : Prop :=
  ∀ (a : L.rational) (v : Vec n), mass (ρ a v) = mass v

theorem norm_formula (v : L.Hilbert n) :
    ‖v‖ ^ 2 = ∑ c : L.Points, mass ((L.realization ρ v).val c.out) := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mass, L.values]

omit [Fintype L.Points] in
theorem mass_of_class (h : L.PreservesMass ρ) (v : L.forms ρ) (g : H) :
    mass (v.val g) = mass (v.val (L.point g).out) := by
  rw [L.recover ρ v g, h]

theorem norm_independent (h : L.PreservesMass ρ) (v : L.Hilbert n)
    (rep : L.Points → H) (section_eq : ∀ c, L.point (rep c) = c) :
    ‖v‖ ^ 2 = ∑ c, mass ((L.realization ρ v).val (rep c)) := by
  rw [L.norm_formula ρ]
  exact Finset.sum_congr rfl fun c _ => by rw [L.mass_of_class ρ h _ (rep c), section_eq]

end Inequality.Ramification.Levels
end
