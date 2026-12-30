import Family
import Selection

noncomputable section
namespace Inequality.Weighted
open New Real Threshold
variable {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)

-- There is enough space between the two precision parameters to pay
-- for the large weight in the projection test.
theorem space (hl : 45 ≤ D.logB) : 1000000 * exp (precision D) ^ 2 ≤ D.b ^ 2 := by
  have margin : 10 + precision D ≤ D.logB := by
    unfold precision
    linarith [D.logX₁_le_logB]
  have thousand : 1000 ≤ exp 10 := by
    have two : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
    calc
      _ ≤ (2 : ℝ) ^ 10 := by norm_num
      _ ≤ exp 1 ^ 10 := by gcongr
      _ = exp 10 := by rw [← exp_nat_mul]; norm_num
  have width : 1000 * exp (precision D) ≤ D.b := by
    refine (mul_le_mul_of_nonneg_right thousand (exp_pos _).le).trans ?_
    rw [← exp_add]
    exact exp_le_exp.mpr margin
  simpa only [mul_pow, show (1000 : ℝ) ^ 2 = 1000000 by norm_num] using
    pow_le_pow_left₀ (by positivity) width 2

theorem reserve {L H : ℝ} (h : 48 ≤ H) (half : L ≤ 2 * H) :
    L + 6 + 2 * overhead * (2 * H + 2) ≤
      (1 - 4 / exp H ^ 2) * (L + 7 + 2 * overhead * (2 * H + 2)) := by
  have paid : 4 * (L + 7 + 2 * overhead * (2 * H + 2)) ≤ exp H ^ 2 := by
    unfold overhead
    nlinarith [add_one_le_exp H]
  field_simp
  linarith only [paid]

theorem budget (hl : 45 ≤ D.logB) {e : ℝ} (hb : 2 * D.b ≤ e) :
    5 * e + D.logB * e + 2 * D.b + 2 * overhead * (2 * precision D + 2) * e ≤
      (1 - 4 / exp (precision D) ^ 2) * (300001 / 100000 * D.logB * e) := by
  have h : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have hx : 10 ^ 8 ≤ D.logX₁ := by linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁]
  have half : D.logB ≤ 2 * precision D := by unfold precision; linarith
  have enough : D.logB + 7 + 2 * overhead * (2 * precision D + 2) ≤
      300001 / 100000 * D.logB := by
    unfold precision overhead
    linarith [D.logX₁_le_logB]
  have ph := Threshold.large D hl
  have share : 0 ≤ 1 - 4 / exp (precision D) ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [add_one_le_exp (precision D)]
  have he : 0 ≤ e := by linarith [show 0 < D.b from exp_pos _]
  have total := (reserve ph half).trans (mul_le_mul_of_nonneg_left enough share)
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right total he, hb]

end Inequality.Weighted
end
