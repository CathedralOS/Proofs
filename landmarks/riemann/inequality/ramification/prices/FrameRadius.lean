import ArithmeticSource

noncomputable section
namespace Inequality.Ramification.FrameCost
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Weights _root_.Inequality.Ramification.Symmetric Real
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def conductor := P.q₁ (@Data.towerExp P (Quadratic.fields cutoff) D) * P.d

def radius : ℝ :=
  let _ := Quadratic.fields cutoff
  6 * (conductor D : ℝ) * ((D.f : ℝ) * width D) ^ 2

theorem conductor_pos : 0 < conductor D :=
  Nat.mul_pos (NeZero.pos _) P.d_prime.pos

theorem conductor_mem :
    (conductor D : O D) ∈ differentIdeal ℤ (O D) :=
  Quadratic.conductor_mem_differentIdeal _ _

theorem conductor_sq :
    let _ := Quadratic.fields cutoff
    (conductor D : ℝ) ^ 2 ≤ exp (11 * D.logB) := by
  let _ := Quadratic.fields cutoff
  have hp := (D.levelPrime_prime 0).one_lt
  have h : conductor D ^ 2 ∣ D.levelPrime 0 - 1 :=
    (pow_dvd_pow_of_dvd P.q₁_mul_d_dvd_q₂ 2).trans
      ((Nat.modEq_iff_dvd' hp.le).mp (D.levelPrime_modEq_one_q₂_sq 0).symm)
  have le := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) h).trans (Nat.sub_le _ _)
  have bound := (Nat.cast_le.mpr le).trans (D.levelPrime_mem 0).2
  rw [Nat.cast_pow, ← exp_nat_mul] at bound
  simpa using bound

include hl

theorem width_le : (width D : ℝ) ≤ radius D := by
  let _ := Quadratic.fields cutoff
  have hf : (1 : ℝ) ≤ D.f := by
    exact_mod_cast (show 0 < D.f from Fintype.card_pos)
  have hw : (1 : ℝ) ≤ width D := by exact_mod_cast (width_gt_one D hl).le
  have hn : (1 : ℝ) ≤ conductor D := by exact_mod_cast conductor_pos D
  have le := le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (width D)) hf
  exact le.trans ((le_self_pow₀ (hw.trans le) (by decide : 2 ≠ 0)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith)))

theorem radius_bound :
    let _ := Quadratic.fields cutoff
    radius D ≤ exp (12 * D.logB) := by
  let _ := Quadratic.fields cutoff
  have hn : (conductor D : ℝ) ≤ exp (6 * D.logB) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [← exp_nat_mul]
    refine (conductor_sq D).trans (exp_le_exp.mpr ?_)
    push_cast
    linarith
  have hw : (width D : ℝ) ≤ exp (3 / 2 * D.logB) := by
    refine (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans ((scale_precise D hl).trans ?_)
    exact exp_le_exp.mpr (by linarith)
  have h6 : (6 : ℝ) ≤ exp D.logB := by linarith [add_one_le_exp D.logB]
  have hf : (D.f : ℝ) ≤ exp D.logB := places D
  unfold radius
  refine (mul_le_mul (mul_le_mul h6 hn (by positivity) (exp_pos _).le)
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul hf hw (by positivity) (exp_pos _).le) 2) (by positivity) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, ← exp_nat_mul, ← exp_add]
  exact exp_le_exp.mpr (by push_cast; linarith)

end Inequality.Ramification.FrameCost
end
