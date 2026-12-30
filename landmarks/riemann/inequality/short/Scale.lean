import Covolume

noncomputable section
namespace Inequality.Short
open New Real
set_option linter.concreteInstances false
variable [F : Construction.Fields] {P : Parameters} (D : Data P)

private theorem scales (hl : 45 ≤ D.logB) :
    D.logB ≤ D.x ∧ D.x ≤ D.x₁ ∧ D.x₁ ≤ D.b := by
  have h := log_nonneg (show 1 ≤ D.logB by linarith)
  have hx := D.mul_log_logB_le_logX
  have hy := D.logX_le_logX₁
  refine ⟨(log_le_iff_le_exp (by linarith)).mp (by linarith), ?_, ?_⟩
  · exact exp_le_exp.mpr (by linarith)
  · exact exp_le_exp.mpr (by linarith [D.logX₁_le_logB])

-- The product q₁d divides q₂² and therefore divides p₀ − 1. This only
-- needs the congruence, without a separate conductor bound.
private theorem level (hl : 45 ≤ D.logB) :
    log D.N ≤ 34 * D.m * D.logB + √D.logB := by
  have hlevel (i) : P.IsPrincipalLevelPrime D.towerExp D.logB (D.levelPrime i) :=
    ⟨D.levelPrime_prime i, D.levelPrime_modEq_one_q₂_sq i, D.levelPrime_mem i⟩
  let M := D.levelPrime 0 * D.levelPrime 1
  let R := F.discr P D.towerExp
  have hM : (M : ℝ) ∈ Set.Icc (D.b ^ 20) (D.b ^ 22) := (hlevel 0).mul_mem_Icc (hlevel 1)
  have hR : R ∈ Set.Icc 1 (D.b ^ 11) := by
    have hp := (D.levelPrime_prime 0).one_lt
    have hd : P.q₁ D.towerExp * P.d ∣ D.levelPrime 0 - 1 :=
      (P.q₁_mul_d_dvd_q₂.pow two_ne_zero).trans
        ((Nat.modEq_iff_dvd' hp.le).mp (D.levelPrime_modEq_one_q₂_sq 0).symm)
    have le := (Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd).trans (Nat.sub_le _ _)
    exact ⟨(F.range P _).1, (F.range P _).2.trans
      ((Nat.cast_le.mpr le).trans (D.levelPrime_mem 0).2)⟩
  have scaled : log (M * R / (2 * π)) ≤ 33 * D.logB := by
    have hM' := (show 0 < D.b ^ 20 from pow_pos (exp_pos _) _).trans_le hM.1
    have hR' := zero_lt_one.trans_le hR.1
    rw [log_le_iff_le_exp (by positivity)]
    calc
      _ ≤ M * R := div_le_self (by positivity) (by linarith [two_le_pi])
      _ ≤ D.b ^ 22 * D.b ^ 11 := mul_le_mul hM.2 hR.2 hR'.le (by positivity)
      _ = _ := by rw [← pow_add]; exact_mod_cast (exp_nat_mul D.logB 33).symm
  obtain ⟨lower, middle, upper⟩ := scales D hl
  have hκ (τ : D.Φ) : (D.weight τ : ℝ) ∈ Set.Icc 1 (exp D.logB) := by
    rw [D.weight_eq, D.exp_logB]
    rw [Data.x, D.exp_logX] at lower middle
    rw [Data.x₁, D.exp_logX₁] at middle upper
    rw [Data.b, D.exp_logB] at upper
    have h := ite_mul_div_mem_Icc (show 1 ≤ D.natX by exact_mod_cast
      (show (1 : ℝ) ≤ D.natX by linarith)) (Nat.cast_le.mp middle) (Nat.cast_le.mp upper)
      (τ ∈ D.bPlaces)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hmean := (sum_log_div_card_mem_Icc hκ).2
  have hm : 1 ≤ (D.m : ℝ) := by
    obtain ⟨e, he, _⟩ := D.exists_m_eq_two_pow
    rw [he]
    exact_mod_cast (show 1 ≤ 2 ^ (e + 1) from Nat.one_le_pow _ _ (by decide))
  apply D.log_N_mem.2.trans
  unfold Parameters.logLevelMin
  change D.m * _ + ((D.m : ℝ) - 1) * log (M * R / (2 * π)) - _ + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg D.m),
    mul_le_mul_of_nonneg_left scaled (sub_nonneg.mpr hm), hl]

theorem support (hl : 45 ≤ D.logB) (U : Finset ℕ)
    (small : ∀ l ∈ U, (l : ℝ) < D.x₁ ∨ l = D.N) :
    ∑ l ∈ U, log l ≤ D.b := by
  obtain ⟨lower, middle, _⟩ := scales D hl
  have hx : 1 ≤ D.x₁ := by linarith
  have sum : ∑ l ∈ U, log l ≤ D.x₁ ^ 2 + log D.N := by
    let S := U.erase D.N
    have sub : S ⊆ Finset.range D.natX₁ := by
      intro l h
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
      have bound := (small l mem).resolve_right ne
      rw [Data.x₁, D.exp_logX₁] at bound
      exact Finset.mem_range.mpr (Nat.cast_lt.mp bound)
    have size : (S.card : ℝ) ≤ D.x₁ := by
      rw [Data.x₁, D.exp_logX₁, Nat.cast_le]
      exact (Finset.card_le_card sub).trans_eq (Finset.card_range _)
    have each (l) (h : l ∈ S) : log l ≤ D.x₁ := by
      obtain ⟨ne, mem⟩ := Finset.mem_erase.mp h
      obtain rfl | h := Nat.eq_zero_or_pos l
      · simpa using zero_le_one.trans hx
      have hpos : 0 < (l : ℝ) := by exact_mod_cast h
      linarith [Real.log_le_sub_one_of_pos hpos, (small l mem).resolve_right ne]
    calc
      _ ≤ ∑ l ∈ insert D.N S, log l := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · simp [S]
        · exact fun l _ _ => log_natCast_nonneg l
      _ = ∑ l ∈ S, log l + log D.N := by
        rw [Finset.sum_insert (show D.N ∉ S by simp [S]), add_comm]
      _ ≤ _ := by
        have h := Finset.sum_le_sum each
        rw [Finset.sum_const, nsmul_eq_mul] at h
        rw [sq]
        exact add_le_add_left (h.trans (mul_le_mul_of_nonneg_right size (exp_pos _).le)) _
  have hm : (D.m : ℝ) ≤ 2 * D.x₁ := by
    have h : 0 ≤ D.logX := one_le_exp_iff.mp (show 1 ≤ D.x by linarith)
    have h' : exp (D.logX / 2) ≤ D.x := exp_le_exp.mpr (by linarith)
    linarith [D.m_mem.2]
  have large : 70 * D.x₁ ^ 2 ≤ D.b := by
    have h : (70 : ℝ) ≤ exp 16 := by
      rw [show (16 : ℝ) = 8 + 8 by norm_num, exp_add]
      nlinarith [Real.add_one_le_exp 8]
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg D.x₁)).trans ?_
    rw [sq, Data.x₁, Data.b, ← exp_add, ← exp_add, exp_le_exp]
    linarith [D.logX₁_le_logB]
  have levelCost : 34 * D.m * D.logB ≤ 34 * (2 * D.x₁) * D.x₁ := by
    have h : 0 ≤ D.logB := by linarith
    gcongr
    exact lower.trans middle
  have hs : √D.logB ≤ D.logB := by
    nlinarith [Real.sq_sqrt (show 0 ≤ D.logB by linarith)]
  nlinarith [level D hl]

theorem five (hl : 45 ≤ D.logB) :
    D.x ^ 99 + 4 * (D.f * D.a * D.logB ^ 3) + 2 * D.b ≤ 5 * (D.f * D.a * D.logB ^ 3) := by
  have hx : D.x ^ 99 ≤ D.b := by
    rw [Data.x, Data.b, ← exp_nat_mul, exp_le_exp]
    norm_num
    linarith [D.logX_le_logX₁, D.logX₁_le_logB]
  have hb : 3 * D.b ≤ D.f * D.a * D.logB ^ 3 := by
    have h : 3 ≤ D.x := by linarith [(scales D hl).1]
    have hf : (1 : ℝ) ≤ D.f := by exact_mod_cast (show 1 ≤ D.f from Fintype.card_pos)
    have hL : 1 ≤ D.logB ^ 3 := one_le_pow₀ (by linarith)
    rw [D.cast_a]
    have pos : 0 < D.b := exp_pos _
    calc 3 * D.b = 1 * (3 * D.b) * 1 := by ring
         _ ≤ _ := by gcongr
  linarith only [hx, hb]

theorem allowance (hl : 45 ≤ D.logB) :
    D.x ^ 99 + 4 * (D.f * D.a * D.logB ^ 3) + 2 * D.b ≤ D.f * D.a * D.logB ^ 4 := by
  refine (five D hl).trans ?_
  have hp : 0 ≤ D.logB := by linarith
  exact (mul_le_mul_of_nonneg_right (show 5 ≤ D.logB by linarith) (by positivity :
    0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3)).trans_eq (by ring)

end Inequality.Short
end
