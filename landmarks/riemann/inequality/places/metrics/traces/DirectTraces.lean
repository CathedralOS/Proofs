import FiniteTraces

noncomputable section
namespace Inequality.Adic.Metrics.Traces
open Matrix Polynomial Finset Module

variable {K : Type*} [Field K] [CharZero K] {t : ℕ}

/-- At degree n the numerator for power k only needs traces through n+k.
    This triangular recurrence includes the empty matrix. -/
theorem directCoefficients (A B : Matrix (Fin t) (Fin t) K)
    (h : ∀ k ∈ Icc 1 t, (A ^ k).trace = (B ^ k).trace)
    (n : ℕ) (hn : n ≤ t) :
    A.charpolyRev.coeff n = B.charpolyRev.coeff n ∧
      ∀ k, 1 ≤ k → n + k ≤ t → (numerator A k).coeff n = (numerator B k).coeff n := by
  induction n with
  | zero =>
    refine ⟨by simp [coeff_zero_eq_eval_zero], fun k hk hkt => ?_⟩
    rw [recurrence A, recurrence B]
    simp [coeff_zero_eq_eval_zero, h k (mem_Icc.mpr ⟨hk, by omega⟩)]
  | succ n ih =>
    have prev := (ih (by omega)).2
    have same : A.charpolyRev.coeff (n + 1) = B.charpolyRev.coeff (n + 1) := by
      have ne : (n : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      apply mul_right_cancel₀ ne
      rw [← coeff_derivative, ← coeff_derivative, first A, first B, coeff_neg, coeff_neg,
        prev 1 le_rfl hn]
    refine ⟨same, fun k hk hkt => ?_⟩
    rw [recurrence A, recurrence B, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul,
      coeff_mul_C, coeff_mul_C, same, h k (mem_Icc.mpr ⟨hk, by omega⟩),
      prev (k + 1) (by omega) (by omega)]

end Inequality.Adic.Metrics.Traces
end
