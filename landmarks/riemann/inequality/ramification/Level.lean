import Covolume

noncomputable section
namespace Inequality.Ramification
open New Real

variable {P : Parameters} {fields : Construction.Fields} (D : @Data P fields)

-- One action for each infinite place. Its orbit length is N − 1.
theorem places : (D.f : ℝ) ≤ D.b := by
  have positive : 0 < D.natB := by
    apply Nat.cast_pos (α := ℝ) |>.mp
    rw [← D.exp_logB]
    exact exp_pos _
  have small : P.q₁ D.towerExp ≤ D.natB :=
    Nat.le_of_dvd positive ((dvd_mul_right _ D.natX₁).trans D.dvd_natB)
  change (Fintype.card (ZMod (P.q₁ D.towerExp))ˣ : ℝ) ≤ exp D.logB
  rw [D.exp_logB, ZMod.card_units_eq_totient]
  exact Nat.cast_le.mpr ((Nat.totient_le _).trans small)

-- Only the lower half of the discriminant range is needed.
theorem orbitLength (hl : 45 ≤ D.logB) : D.b ^ 9 ≤ (D.N : ℝ) - 1 := by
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
  have level : 10 * D.logB ≤ log D.N := by
    refine le_trans ?_ D.log_N_mem.1
    unfold Parameters.logLevelMin
    have mean : 0 ≤ (D.m : ℝ) * ((∑ τ : D.Φ, log (D.weight τ)) / Fintype.card D.Φ) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg
        (Finset.sum_nonneg fun _ _ => log_natCast_nonneg _) (Nat.cast_nonneg _))
    have lower := le_mul_of_one_le_left (by linarith : 0 ≤ log (M * R / (2 * π)))
      (show 1 ≤ (D.m : ℝ) - 1 by linarith)
    change _ ≤ _ + ((D.m : ℝ) - 1) * log (M * R / (2 * π)) - _
    linarith only [mean, lower, hscaled, hl]
  have hb : 2 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have h10 : D.b ^ 10 ≤ (D.N : ℝ) := by
    have h := (le_log_iff_exp_le (Nat.cast_pos.mpr D.N_prime.pos)).mp level
    rw [show (10 : ℝ) = (10 : ℕ) by norm_num, exp_nat_mul] at h
    exact h
  rw [show 10 = 9 + 1 by decide, pow_succ] at h10
  have h9 : 1 ≤ D.b ^ 9 := one_le_pow₀ (by linarith)
  nlinarith

theorem fraction (hl : 45 ≤ D.logB) :
    (D.f : ℝ) / (D.N - 1 : ℕ) ≤ (D.b ^ 8)⁻¹ := by
  rw [Nat.cast_pred D.N_prime.pos]
  have hb : 0 < D.b := exp_pos _
  calc
    _ ≤ D.b / D.b ^ 9 := div_le_div₀ hb.le (places D) (by positivity) (orbitLength D hl)
    _ = _ := by field_simp

end Inequality.Ramification
end
