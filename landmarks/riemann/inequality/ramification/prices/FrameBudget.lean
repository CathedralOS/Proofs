import CostPooling

noncomputable section
namespace Inequality.Ramification.FrameCost
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Weights _root_.Inequality.Ramification.Symmetric Real
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl

theorem frame_charge (power : ℕ) :
    let _ := Quadratic.fields cutoff
    4 ^ D.f * (radius D ^ power) ^ totalDegree D ≤
      exp (D.f * D.a * ((1 + 12 * power) * D.logB)) := by
  let _ := Quadratic.fields cutoff
  rw [← Nat.cast_mul, exp_nat_mul]
  have large : 1 ≤ radius D := le_trans
    (by exact_mod_cast (width_gt_one D hl).le : (1 : ℝ) ≤ width D) (width_le D hl)
  refine pool (Nat.le_mul_of_pos_right _ (order_pos D)) (degree_le D)
    (by norm_num) (one_le_pow₀ large) ?_
  have four : 4 ≤ exp D.logB := by linarith [add_one_le_exp D.logB]
  refine (mul_le_mul four (pow_le_pow_left₀ (zero_le_one.trans large) (radius_bound D hl) power)
    (zero_le_one.trans (one_le_pow₀ large)) (exp_pos _).le).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  ring

theorem frame_budget (power : ℕ) (cap : power ≤ 6) :
    let _ := Quadratic.fields cutoff
    4 ^ D.f * (radius D ^ power) ^ totalDegree D ≤ exp (D.f * D.a * D.logB ^ 3) := by
  let _ := Quadratic.fields cutoff
  refine (frame_charge D hl power).trans (exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have limit : (power : ℝ) ≤ 6 := by exact_mod_cast cap
  have large := pow_le_pow_left₀ (by norm_num) hl 2
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

theorem denominator_budget {r : ℕ} (pos : 0 < r)
    (small : (r : ℝ) ≤ exp (49 * @Data.logB P (Quadratic.fields cutoff) D)) :
    allowance D r := by
  let _ := Quadratic.fields cutoff
  have large : (1 : ℝ) ≤ width D := by exact_mod_cast (width_gt_one D hl).le
  have hw : (width D : ℝ) ≤ exp (2 * D.logB) :=
    (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
      ((scale_precise D hl).trans (exp_le_exp.mpr (by linarith)))
  refine scaled_cost D hl (x := (r : ℝ) ^ 2 * width D) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by exact_mod_cast pos : (1 : ℝ) ≤ r)) large) ?_
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) small 2) hw
    (Nat.cast_nonneg _) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring

end Inequality.Ramification.FrameCost
end
