import MinorCost

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} (v : Adic.Place)

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- Assign costs to both axes. Each permutation visits each row exactly
    once, so the product of the row weights is the same in every term. -/
theorem scaled_det (M : Matrix (Fin n) (Fin n) ℂ) (row col : Fin n → ℝ)
    (hr : ∀ i, 0 < row i) (hc : ∀ j, 0 < col j)
    (bound : ∀ i j, value v (M i j) * row i ≤ col j) :
    value v M.det * (∏ i, row i) ≤ ∏ j, col j := by
  classical
  have pos : 0 < ∏ i, row i := prod_pos fun i _ => hr i
  rw [← le_div_iff₀ pos, det_apply]
  let limit := (∏ j, col j) / (∏ i, row i)
  have term (σ : Equiv.Perm (Fin n)) :
      value v (∏ j, M (σ j) j) ≤ limit := by
    refine (le_div_iff₀ pos).mpr ?_
    rw [map_prod, ← Equiv.prod_comp σ row, ← prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun j _ => mul_nonneg (nonneg v _) (hr _).le)
      (fun j _ => bound _ _)
  suffices h : ∀ s : Finset (Equiv.Perm (Fin n)),
      value v (∑ σ ∈ s, Equiv.Perm.sign σ • ∏ j, M (σ j) j) ≤ limit from h _
  intro s
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, map_zero]
    exact div_nonneg (prod_nonneg fun j _ => (hc j).le) pos.le
  | @insert σ s h ih =>
    rw [sum_insert h]
    change ‖v.iso (_ + _)‖ ≤ _
    rw [map_add]
    refine (PadicAlgCl.isNonarchimedean v.below _ _).trans (max_le ?_ ih)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
    · rw [e, one_smul]
      exact term σ
    · rw [e, Units.neg_smul, one_smul, map_neg, norm_neg]
      exact term σ

end Inequality.Divisibility.Minors
end
