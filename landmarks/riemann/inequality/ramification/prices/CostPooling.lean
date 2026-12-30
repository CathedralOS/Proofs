import ReceiveCharge
import FrameRadius

noncomputable section
namespace Inequality.Ramification.FrameCost
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Weights _root_.Inequality.Ramification.Symmetric Real
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open scoped NNReal

theorem pool {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    {x y z : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) (limit : x * y ≤ z) :
    x ^ i * y ^ j ≤ z ^ n := by
  have hz := (mul_nonneg (zero_le_one.trans hx) (zero_le_one.trans hy)).trans limit
  let X : ℝ≥0 := ⟨x, zero_le_one.trans hx⟩
  let Y : ℝ≥0 := ⟨y, zero_le_one.trans hy⟩
  let Z : ℝ≥0 := ⟨z, hz⟩
  have le : X ^ i * Y ^ j ≤ Z ^ n :=
    Transported.pool_costs ℝ≥0 ℕ (· * ·) (· ^ ·) 1 (· ≤ ·) (· ≤ ·)
      (fun _ _ _ => le_trans) (fun _ _ _ => pow_le_pow_right₀)
      (fun a b c d h k => mul_le_mul h k zero_le zero_le)
      (fun a b n => (mul_pow a b n).symm.le)
      (fun _ _ _ h => pow_le_pow_left₀ zero_le h _)
      X Y Z i j n hx hy hi hj limit
  exact_mod_cast le

theorem degree_le :
    let _ := Quadratic.fields cutoff
    totalDegree D ≤ D.f * D.a := by
  let _ := Quadratic.fields cutoff
  rw [totalDegree, mul_comm]
  apply Nat.mul_le_mul_right
  rw [D.f_eq_card_aPlaces_mul]
  exact Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr (NeZero.pos _))

theorem allowance_of_base (x : ℝ) (one : 1 ≤ x)
    (small : 4 * x ≤ exp ((@Data.logB P (Quadratic.fields cutoff) D) ^ 3)) :
    let _ := Quadratic.fields cutoff
    4 ^ D.f * x ^ totalDegree D ≤ exp (D.f * D.a * D.logB ^ 3) := by
  let _ := Quadratic.fields cutoff
  rw [← Nat.cast_mul, exp_nat_mul]
  exact pool (Nat.le_mul_of_pos_right _ (order_pos D)) (degree_le D)
    (by norm_num) one small

include hl

theorem scaled_cost {x : ℝ} (hx : 1 ≤ x)
    (le : x ≤ exp (100 * @Data.logB P (Quadratic.fields cutoff) D)) :
    let _ := Quadratic.fields cutoff
    4 ^ D.f * x ^ totalDegree D ≤ exp (D.f * D.a * D.logB ^ 3) := by
  let _ := Quadratic.fields cutoff
  apply allowance_of_base D x hx
  have four : 4 ≤ exp D.logB := by linarith [add_one_le_exp D.logB]
  refine (mul_le_mul four le (zero_le_one.trans hx) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  have pow := pow_le_pow_left₀ (by norm_num) hl 2
  nlinarith [mul_le_mul_of_nonneg_right pow (by linarith : 0 ≤ D.logB)]

end Inequality.Ramification.FrameCost
end
