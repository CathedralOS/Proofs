import ShortSpan

noncomputable section
namespace Inequality.Covering

theorem squares_formula (n : ℕ) :
    squares n = n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp [squares]
  | succ n ih =>
    unfold squares at *
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Bound the sum of squares at twice the number x of complex
    coordinates, allowing the archimedean span to have lower dimension. -/
theorem diameter_bound {n : ℕ} {x N : ℝ} (hn : (n : ℝ) ≤ 2 * x)
    (hx : 2 ≤ x) (hN : 0 < N) :
    2 * (Real.sqrt (squares n) / (1 / N)) < 4 * N * x * Real.sqrt x := by
  have h : squares n < 4 * x ^ 3 := by
    rw [squares_formula]
    calc
      _ ≤ (2 * x) * (5 / 2 * x) * (9 / 2 * x) / 6 := by
        gcongr <;> linarith
      _ < _ := by linarith only [show 0 < x ^ 3 by positivity]
  have root : Real.sqrt (squares n) < 2 * x * Real.sqrt x := by
    apply (Real.sqrt_lt (by unfold squares; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _))
      (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact h.trans_eq (by ring)
  rw [one_div, div_inv_eq_mul]
  linarith only [mul_lt_mul_of_pos_left root hN]

theorem half_radius {x N : ℝ} (hx : 2 ≤ x) (hN : 0 < N) :
    4 * N * x * Real.sqrt x ≤ 6 * N * x ^ 2 / 2 := by
  have h : Real.sqrt x ≤ 3 / 4 * x := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    linarith only [mul_le_mul_of_nonneg_right hx (show 0 ≤ x by positivity), hx]
  linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ N * x by positivity)]

end Inequality.Covering
end
