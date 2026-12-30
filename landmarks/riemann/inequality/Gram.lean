import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Inequality
open Finset Matrix Real
open scoped ComplexOrder

-- The uniform diagonal bound only needs the trace, so apply the tangent
-- inequality for exp to each eigenvalue. This also covers a singular Gram matrix.
theorem traceBound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {h : ℝ}
    (pos : M.PosSemidef) (ht : M.trace.re ≤ n * exp h) : ‖M.det‖ ≤ exp (n * h) := by
  let values := pos.isHermitian.eigenvalues
  have sum : ∑ i, values i ≤ n * exp h := by
    rw [pos.isHermitian.trace_eq_sum_eigenvalues] at ht
    simpa [values, Complex.re_sum] using ht
  have one (x : ℝ) : x ≤ exp (h + (x / exp h - 1)) := by
    rw [exp_add]
    calc
      _ = exp h * (x / exp h - 1 + 1) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
  rw [pos.isHermitian.det_eq_prod_eigenvalues, norm_prod]
  calc
    _ ≤ ∏ i, exp (h + (values i / exp h - 1)) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      simpa [values, abs_of_nonneg (pos.eigenvalues_nonneg i)] using one (values i)
    _ ≤ _ := by
      rw [← exp_sum, exp_le_exp, sum_add_distrib, sum_sub_distrib, ← sum_div]
      have bound := (div_le_iff₀ (exp_pos h)).mpr sum
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      linarith

theorem uniformGram {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} {h : ℝ}
    (pos : M.PosSemidef) (diag : ∀ i, (M i i).re ≤ exp h) : ‖M.det‖ ≤ exp (n * h) := by
  apply traceBound pos
  simpa [Matrix.trace, Complex.re_sum] using
    (sum_le_sum (s := univ) (fun i _ => diag i))

end Inequality
