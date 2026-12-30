import InsertLevel
import Level
import Allowance

namespace Quadratic.Level.Finite
open New NumberField Real
attribute [local instance] residueClass

theorem auxiliary_lt {P : Parameters} {fields : Construction.Fields}
    (D : @Data P fields) (hl : 45 ≤ D.logB) (i : Fin 2) : D.levelPrime i < D.N := by
  let M := D.levelPrime 0 * D.levelPrime 1
  let R := fields.discr P D.towerExp
  have hlevel (i) : P.IsPrincipalLevelPrime D.towerExp D.logB (D.levelPrime i) :=
    ⟨D.levelPrime_prime i, D.levelPrime_modEq_one_q₂_sq i, D.levelPrime_mem i⟩
  have hM : D.b ^ 20 ≤ (M : ℝ) := ((hlevel 0).mul_mem_Icc (hlevel 1)).1
  have hR : 1 ≤ R := (fields.range P _).1
  have hscaled : 19 * D.logB ≤ log (M * R / (2 * π)) := by
    have positive : 0 < (M : ℝ) := (pow_pos (exp_pos _) _).trans_le hM
    have hπ : 2 * π ≤ exp D.logB := by linarith [pi_le_four, add_one_le_exp D.logB]
    rw [le_log_iff_exp_le (by positivity), le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left hπ (exp_pos _).le).trans ?_
    rw [← exp_add, show 19 * D.logB + D.logB = (20 : ℕ) * D.logB by push_cast; ring,
      exp_nat_mul]
    exact hM.trans (le_mul_of_one_le_right positive.le hR)
  have hm : 2 ≤ (D.m : ℝ) := by
    obtain ⟨e, he, _⟩ := D.exists_m_eq_two_pow
    rw [he]
    exact_mod_cast (show 2 ≤ 2 ^ (e + 1) from Nat.le_self_pow (by omega) _)
  have bigger : 11 * D.logB < log D.N := by
    refine lt_of_lt_of_le ?_ D.log_N_mem.1
    unfold Parameters.logLevelMin
    have mean : 0 ≤ (D.m : ℝ) * ((∑ τ : D.Φ, log (D.weight τ)) / Fintype.card D.Φ) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => log_natCast_nonneg _) (Nat.cast_nonneg _))
    have lower := le_mul_of_one_le_left (by linarith : 0 ≤ log (M * R / (2 * π)))
      (show 1 ≤ (D.m : ℝ) - 1 by linarith)
    change _ < _ + ((D.m : ℝ) - 1) * log (M * R / (2 * π)) - _
    linarith only [mean, lower, hscaled, hl]
  have ub : (D.levelPrime i : ℝ) < (D.N : ℝ) := by
    refine (D.levelPrime_mem i).2.trans_lt ?_
    rw [← exp_nat_mul]
    apply (lt_log_iff_exp_lt (Nat.cast_pos.mpr D.N_prime.pos)).mp
    exact_mod_cast bigger
  exact_mod_cast ub

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))
    (hl : 45 ≤ @Data.logB P (fields cutoff) D)

include hl

theorem separate : IsCoprime (n D) (scale D) := by
  let _ := fields cutoff
  have h (i : Fin 2) : IsCoprime (n D) (auxiliary D i : O D) :=
    (Nat.coprime_primes D.N_prime (D.levelPrime_prime i) |>.mpr (auxiliary_lt D hl i).ne').cast
  apply ((h 0).mul_right (h 1)).of_isCoprime_of_dvd_right
  let f := RingOfIntegers.mapRingHom (algebraMap (QuadField P.d) (E D))
  refine ⟨f D.piMBar, ?_⟩
  change (D.levelPrime 0 : O D) * D.levelPrime 1 = f (star D.piMBar) * f D.piMBar
  rw [← map_mul, mul_comm (star D.piMBar), D.piMBar_mul_star, map_mul, map_natCast, map_natCast]

theorem width_pos : 0 < width D := by
  let _ := fields cutoff
  have hr := (Inequality.Adic.Ratios.scales D hl).2.1
  change 0 < D.r + 1 - D.m
  omega

end Quadratic.Level.Finite
