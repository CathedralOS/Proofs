import SourceWeights

namespace Inequality.Ramification.Weights
open New Quadratic.Level Finset Real
open scoped Nat
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))
  (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Keep the factorial in the dimension estimate. Cancelling it against the
binomial coefficient leaves a descending product of length exactly k − 1. -/
theorem row_bound (k a : ℕ) (hk : 1 ≤ k) :
    (k + a - 1).choose a * (k - 1)! ≤ (k + a) ^ (k - 1) := by
  rw [Nat.choose_symm_of_eq_add (n := k + a - 1) (a := a) (b := k - 1) (by omega),
    Nat.mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

include hl

theorem factorial_bound :
    Fintype.card (Index D) * ((width D - 1)!) ^ Fintype.card (Label D) ≤
      ((width D + longOrder D) ^ (width D - 1)) ^ Fintype.card (Label D) := by
  have each (τ : Label D) : Fintype.card (Monomial D τ) * (width D - 1)! ≤
      (width D + longOrder D) ^ (width D - 1) := by
    have le : degree D τ ≤ longOrder D := by unfold degree; split <;> omega
    rw [card_monomial]
    exact (row_bound _ _ (width_gt_one D hl).le).trans
      (Nat.pow_le_pow_left (Nat.add_le_add_left le _) _)
  unfold Index
  rw [Fintype.card_pi, ← card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_le_pow_card _ _ _ fun τ _ => each τ

theorem scale_precise :
    (width D : ℝ) + longOrder D ≤
      exp ((1 + 2 / 10^12) * @Data.logB P (Quadratic.fields cutoff) D) := by
  let _ := Quadratic.fields cutoff
  have logs := D.logX_le_logX₁
  have logs' := D.logX₁_le_logB
  have hr : (D.r : ℝ) ≤ D.b := by
    calc
      _ ≤ 3 * exp (5 * D.logX) := D.r_mem.2
      _ ≤ exp 2 * exp (5 * D.logX) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 2]) (exp_pos _).le
      _ ≤ D.b := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  have hm : 0 < D.m := by
    obtain ⟨e, eq, _⟩ := D.exists_m_eq_two_pow
    rw [eq]
    positivity
  have hw : (width D : ℝ) ≤ D.r := by
    exact_mod_cast (show D.r + 1 - D.m ≤ D.r by omega)
  have hx : 1 ≤ D.x := (Inequality.Adic.Ratios.scales D hl).1
  have hxlog : 1 ≤ D.logX := by
    have hlb : 1 ≤ log D.logB := (le_log_iff_exp_le (by linarith)).mpr
      (Real.exp_one_lt_d9.le.trans (by linarith))
    linarith [D.mul_log_logB_le_logX]
  have add : D.x + 1 ≤ exp (2 * D.logB / 10^12) := by
    calc
      _ ≤ 2 * D.x := by linarith
      _ ≤ exp 1 * exp D.logX :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (exp_pos _).le
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
  change (width D : ℝ) + D.a ≤ exp ((1 + 2 / 10^12) * D.logB)
  rw [D.cast_a]
  calc
    _ ≤ (D.x + 1) * D.b := by rw [add_mul, one_mul, add_comm]; exact add_le_add_right (hw.trans hr) _
    _ ≤ exp (2 * D.logB / 10^12) * D.b := mul_le_mul_of_nonneg_right add (exp_pos _).le
    _ = _ := by
      unfold Data.b
      rw [← exp_add]
      congr 1
      ring

theorem factorial_exp :
    (Fintype.card (Index D) : ℝ) * ((width D - 1)! : ℝ) ^ Fintype.card (Label D) ≤
      exp ((1 + 2 / 10^12) * @Data.logB P (Quadratic.fields cutoff) D *
        (width D - 1 : ℕ) * Fintype.card (Label D)) := by
  have lifted := Nat.cast_le (α := ℝ) |>.mpr (factorial_bound D hl)
  push_cast at lifted
  rw [mul_comm _ (Fintype.card (Label D) : ℝ), Real.exp_nat_mul,
    mul_comm _ ((width D - 1 : ℕ) : ℝ), Real.exp_nat_mul]
  exact lifted.trans (pow_le_pow_left₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) (scale_precise D hl) _) _)

theorem factorial_log :
    log (Fintype.card (Index D)) + Fintype.card (Label D) * log ((width D - 1)! : ℝ) ≤
      (1 + 2 / 10^12) * @Data.logB P (Quadratic.fields cutoff) D *
        (width D - 1 : ℕ) * Fintype.card (Label D) := by
  have pos := index_pos D hl
  have pos' := Nat.factorial_pos (width D - 1)
  have h := log_le_log (by positivity) (factorial_exp D hl)
  rwa [log_mul (by positivity) (by positivity), log_pow, log_exp] at h

/-- The original factorial-weighted upper bound follows by enlarging both
the exponential base and the exponent. -/
theorem factorial_pinned :
    (Fintype.card (Index D) : ℝ) * ((width D - 1)! : ℝ) ^ Fintype.card (Label D) ≤
      (((√√(exp (@Data.logB P (Quadratic.fields cutoff) D))) ^ 5) ^ width D) ^
        Fintype.card (Label D) := by
  refine (factorial_exp D hl).trans ?_
  rw [← Real.exp_half, ← Real.exp_half, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, exp_le_exp]
  let L := @Data.logB P (Quadratic.fields cutoff) D
  have le : (1 + 2 / 10^12) * L ≤ (5 : ℕ) * (L / 2 / 2) := by
    dsimp [L]
    norm_num
    linarith
  have nonneg : 0 ≤ L := le_trans (by norm_num) hl
  rw [mul_comm _ (Fintype.card (Label D) : ℝ), mul_comm _ ((width D - 1 : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (by exact_mod_cast Nat.sub_le (width D) 1)
    le (by positivity) (by positivity)) (by positivity)

end Inequality.Ramification.Weights
