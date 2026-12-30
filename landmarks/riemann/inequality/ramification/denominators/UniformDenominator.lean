import FiniteClasses
import FromUnitary

noncomputable section
namespace Inequality.Ramification.Denominators
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- A single natural number clears the entries of one matrix in
    every rational left coset. No congruence subgroup occurs here. -/
def Uniform (r : ℕ) : Prop :=
  ∀ X : Ambient D, ∃ γ : (standard D).rational, Clears (r : O D) (γ.val * X).val

def Bounded : Prop := ∃ r : ℕ, 0 < r ∧ Uniform D r

/-- The same integer also clears the inverse. -/
theorem inverse {r : ℕ} {X : Ambient D} (h : Clears (r : O D) X.val) :
    Clears (r : O D) (X⁻¹).val := by
  intro i j
  have integral := star_integral (E D) (h j i)
  have fixed : Star.star (diagonal (E D) (r : O D).val) = diagonal (E D) (r : O D).val := by
    change Star.star (diagonal (E D) (r : E D)) = diagonal (E D) (r : E D)
    rw [map_natCast, star_natCast]
  rw [star_mul, fixed, mul_comm] at integral
  exact integral

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def representatives {r : ℕ} (h : Uniform D r) :
    Representatives (standard D) hl (r : O D) where
  rep c := (h c.out).choose.val * c.out
  forward c := (h c.out).choose_spec
  backward c := inverse D (h c.out).choose_spec
  projection c := by
    let L := standardLevel D hl
    exact (DoubleCoset.mk_mem_mul (H := L.rational) (K := L.level)
      (h c.out).choose c.out).trans (L.point_out c)

theorem finite_points (h : Bounded D) : Finite (standardLevel D hl).Points := by
  obtain ⟨r, hr, h⟩ := h
  exact (representatives D hl h).finite (Nat.cast_ne_zero.mpr hr.ne')

end Inequality.Ramification.Denominators
end
