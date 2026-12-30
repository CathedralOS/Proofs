import ExchangeBound

namespace Inequality.Divisibility.Minors
open Matrix Adic Finset
variable {n : ℕ}

private theorem changed_identity (i j : Fin n) (ne : j ≠ i) (a p : Vec n) :
    (((1 : Matrix (Fin n) (Fin n) ℂ).updateCol i a) *ᵥ p) j = p j + p i * a j := by
  simp only [mulVec, dotProduct]
  rw [← add_sum_erase _ _ (mem_univ i), updateCol_self]
  have rest : ∑ k ∈ univ.erase i,
      (1 : Matrix (Fin n) (Fin n) ℂ).updateCol i a j k * p k = p j := by
    rw [sum_eq_single j]
    · rw [updateCol_ne ne, one_apply_eq, one_mul]
    · intro k hk hj
      rw [updateCol_ne (ne_of_mem_erase hk), one_apply_ne hj.symm, zero_mul]
    · simp [ne]
  rw [rest, mul_comm, add_comm]

/-- A change in coordinate i corrects every other coordinate by one product. -/
theorem correction (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (ne : j ≠ i)
    (a x : Vec n) (unit : IsUnit M.det) (next : IsUnit (M.updateCol i a).det) :
    ((M.updateCol i a)⁻¹ *ᵥ x) j =
      (M⁻¹ *ᵥ x) j - ((M.updateCol i a)⁻¹ *ᵥ x) i * (M⁻¹ *ᵥ a) j := by
  let p := (M.updateCol i a)⁻¹ *ᵥ x
  have eq : (M⁻¹ * M.updateCol i a) *ᵥ p = M⁻¹ *ᵥ x := by
    unfold p
    rw [← mulVec_mulVec, mulVec_mulVec x, mul_nonsing_inv _ next, one_mulVec]
  rw [mul_updateCol, nonsing_inv_mul _ unit] at eq
  exact eq_sub_of_add_eq ((changed_identity i j ne _ p).symm.trans (congrFun eq j))

end Inequality.Divisibility.Minors
