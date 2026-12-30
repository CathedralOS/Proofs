import ClearAdeles
import Mathlib.NumberTheory.NumberField.House
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Finite
open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- The denominator must be chosen after the family. Even one diagonal
entry can defeat any prescribed positive denominator. -/
theorem no_uniform_denominator (r : ℕ) (hr : 0 < r) :
    ∃ x : Adeles K, diagonal K (r : K) * x ∉ integers K := by
  have nz : (r : K) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  refine ⟨diagonal K ((r : K)⁻¹ * (2 : K)⁻¹), ?_⟩
  rw [← map_mul, ← mul_assoc, mul_inv_cancel₀ nz, one_mul, diagonal_iff]
  rintro ⟨a, ha⟩
  have ne : a ≠ 0 := by
    rintro rfl
    exact (inv_ne_zero (by norm_num : (2 : K) ≠ 0)) ha
  obtain ⟨σ, large⟩ := exists_conjugate_one_le_norm ne
  rw [← ha, map_inv₀, map_ofNat, norm_inv] at large
  norm_num at large

open Lean in
run_cmd do
  for name in [``clear_adele, ``clear_multiple, ``clear_family, ``no_uniform_denominator] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked finite adelic denominators and the quantifier-order control"

end Quadratic.Level.Finite
