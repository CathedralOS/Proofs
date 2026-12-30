import FiniteClassSet

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

variable {r : ℕ} {X : Ambient D}

/-- Approximate a finite integral multiple by a single global numerator.
    Dividing the congruence modulo r² by r retains one factor of r. -/
theorem approximate (hr : 0 < r) (z : A D) (hz : embed D (r : E D) * z ∈ integers (E D)) :
    ∃ v : E D, ∃ u ∈ integers (E D), embed D v = z + (r : A D) * u := by
  let y : integers (E D) := ⟨_, hz⟩
  let t := ((r ^ 2 : ℕ) : O D)
  have nz : t ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hr.ne')
  obtain ⟨a, ha⟩ := diagonal_surjective (E D) nz (reduce (E D) t y)
  have red : reduce (E D) t (integer (E D) a - y) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr ha
  obtain ⟨u, hu, eq⟩ := (reduce_zero_iff (E D) t _).mp red
  change embed D (↑(r ^ 2) : E D) * u = embed D a.val - embed D (r : E D) * z at eq
  rw [Nat.cast_pow, map_pow, map_natCast] at eq
  refine ⟨(r : E D)⁻¹ * a.val, u, hu, ?_⟩
  have cancel : embed D (r : E D)⁻¹ * (r : A D) = 1 := by
    rw [← map_natCast (embed D), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr.ne'), map_one]
  rw [map_mul, show embed D a.val = (r : A D) * (z + (r : A D) * u) by
      rw [mul_add, ← mul_assoc, ← sq, eq]; abel,
    ← mul_assoc, cancel, one_mul]

theorem near_column (hr : 0 < r) (h : Clears (r : O D) X.val) (j : Fin (width D)) :
    ∃ v : Minimum.Vector D, ∃ u : Fin (width D) → A D,
      (∀ i, u i ∈ integers (E D)) ∧
      embed D ∘ v = X.val.col j + (r : A D) • u := by
  choose v u hu eq using fun i => approximate D hr (X.val i j) (h i j)
  exact ⟨v, u, hu, funext eq⟩

end Inequality.Ramification.Pairing
end
