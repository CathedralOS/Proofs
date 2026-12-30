import Covolume

noncomputable section
namespace Inequality.Threshold
open New Real
variable {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)

def precision : ℝ := D.logB / 2 + D.logX₁ + 2

private theorem scales (hl : 45 ≤ D.logB) :
    0 ≤ D.logX₁ ∧ 10 ^ 12 ≤ D.logB := by
  have h : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have hx : 100 ≤ D.logX := by linarith [D.mul_log_logB_le_logX]
  have hy : 10 ^ 8 ≤ D.logX₁ := by linarith [D.logX_le_logX₁]
  constructor
  · linarith
  · linarith [D.logX₁_le_logB]

theorem large (hl : 45 ≤ D.logB) : 48 ≤ precision D := by
  obtain ⟨hx, hb⟩ := scales D hl
  unfold precision
  linarith

theorem below (hl : 45 ≤ D.logB) : precision D ≤ D.logB := by
  unfold precision
  linarith [D.logX₁_le_logB]

theorem room (hl : 45 ≤ D.logB) :
    4 / exp (precision D) ^ 2 * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ D.b := by
  have growth : exp (precision D) ^ 2 = exp 4 * D.x₁ ^ 2 * D.b := by
    rw [sq, ← exp_add, show precision D + precision D =
      4 + (D.logX₁ + D.logX₁) + D.logB by unfold precision; ring]
    simp only [exp_add, Data.x₁, Data.b, sq]
  have margin : 12 ≤ exp 4 := by
    have h : (2 : ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    calc
      _ ≤ (2 : ℝ) ^ 4 := by norm_num
      _ ≤ exp 1 ^ 4 := by gcongr
      _ = exp 4 := by rw [← exp_nat_mul]; norm_num
  have hx : 1 ≤ D.x₁ := one_le_exp_iff.mpr (scales D hl).1
  have hb : 1 ≤ D.b := one_le_exp_iff.mpr (by linarith)
  have spare : D.b ≤ D.x₁ ^ 2 * D.b ^ 2 := by
    calc
      D.b = 1 ^ 2 * D.b := by ring
      _ ≤ D.x₁ ^ 2 * D.b ^ 2 := by gcongr; nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (exp_pos _) _), growth]
  linarith only [spare, mul_le_mul_of_nonneg_right margin
    (show 0 ≤ D.x₁ ^ 2 * D.b ^ 2 by positivity)]

theorem coefficient (hl : 45 ≤ D.logB) :
    D.logB + 8 * precision D + 5 ≤ (500001 / 100000 : ℝ) * D.logB := by
  unfold precision
  linarith [(scales D hl).2, D.logX₁_le_logB]

end Inequality.Threshold
end
