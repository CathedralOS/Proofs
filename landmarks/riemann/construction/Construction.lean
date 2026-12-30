noncomputable section
open New Real Filter Estimate

namespace Construction

/-- A certificate for one projection. The same sparse set determines both
the count and the weights in the target interval for the auxiliary prime. -/
def Support (C : Context) : Admissible := fun P D =>
  1e12 * C.bound P ≤ log D.logB ∧ 128 ≤ D.logB ∧
  ∃ T : Finset (P.Φ D.towerExp),
    D.countB = T.card ∧
    (∀ σ ∈ T, P.placeClass (P.q₀.dvd_mul_right (towerDeg D.towerExp)) σ = -1) ∧
    P.IsSparse D.towerExp ((D.r + 1 - D.m) * (5 * D.r)) T ∧
    Levels C P D.towerExp D.m (fun τ => if τ ∈ T then D.natB else D.a / D.natX₁) D.logB

/-- Construct the projection, fixing x, ranks, tower, cutoffs and the count of b-places. -/
lemma atScale (C : Context) (P : Parameters) {x n : ℕ} {W : ℝ}
    (h_scale : P.IsLargeScale C n (log x) W)
    (h_window : ∀ k : ℕ, 1 < k → ((P.q₀ * P.d : ℕ) : ℝ) ^ k ≤ W ^ (n + 7) →
      ∀ U ∈ Set.Icc W (W ^ (n + 7)), ∃ p : ℕ,
        p.Prime ∧ p ≡ 1 [MOD (P.q₀ * P.d) ^ k] ∧ log p ∈ Set.Icc U (U + W)) :
    ∃ D : Scales P, Support C P D ∧
      D.natX = x ∧ D.natX₁ = ⌊exp W⌋₊ ∧
      IsLeast {b : ℕ | D.q₁ * D.natX₁ ∣ b ∧ exp (W ^ 6) < b} D.natB ∧
      IsLeast {k : ℕ | (∃ j : ℕ, k = 2 ^ j) ∧ √x ≤ k} D.m ∧
      IsLeast {k : ℕ | (∃ j : ℕ, k = 3 ^ j) ∧ (x : ℝ) ^ 5 ≤ k} D.r ∧
      W - 1 ≤ D.logX₁ ∧ D.logB ∈ Set.Icc (W ^ 6) (W ^ 6 + 1) := by
  -- Insert the rank, sparsity, and prime-window estimates.
  have h_levels := levels C P hm_two hW_pos (by linarith : 7 ≤ L) hL_sq hκ
    (h_scale.q₁_mul_d_le_exp hs hL.1) h_classNumber_le h_window
  have hb_dvd : P.q₁ s * ⌊exp W⌋₊ ∣ b := hb.1.1
  obtain ⟨hx₁_lower : W - 1 ≤ log ⌊exp W⌋₊, hx₁_upper : log ⌊exp W⌋₊ ≤ W⟩ :=
    log_floor_exp_mem_Icc (zero_le_one.trans hW_one)
  have h_log_log : log (log ⌊exp W⌋₊) ≤ log W :=
    log_le_log (by linarith [h_scale.mul_y_le_W]) hx₁_upper
  let D : Scales P :=
    { m, r, towerExp := s, countB := T.card
      natX := x, natX₁ := ⌊exp W⌋₊, natB := b
      logX := log x, logX₁ := log ⌊exp W⌋₊, logB := log b
      exp_logX := exp_log hx_pos
      exp_logX₁ := exp_log (mod_cast Nat.floor_pos.2 (one_le_exp (by linarith)))
      exp_logB := hb_eq
      mul_log_logB_le_logX := by linarith [h_scale.log_W_le]
      logX_le_logX₁ := by linarith [h_scale.mul_y_le_W]
      logX₁_le_logB := by linarith
      log_logX₁_le_log_logB := by linarith
      m_mem := ⟨hm_lower, hm_upper⟩, r_mem := ⟨hr.1.2, hr_upper⟩
      exists_m_eq_two_pow := ⟨e, hm_pow, hs_eq⟩, exists_r_eq_three_pow := hr_pow
      towerExp_le := hs, dvd_natB := hb_dvd
      towerDeg_le_card_bPlaces_mul := by grw [h_card, hL.1] }
  have supported : Support C P D := by
    refine ⟨?_, ?_, T, rfl, h_class_T, h_sparse, h_levels⟩
    · change 1e12 * C.bound P ≤ log (log b)
      linarith [h_scale.const_le, log_nonneg hW_one]
    · change 128 ≤ log b
      linarith
  exact ⟨D, supported, rfl, rfl, hb,
    by simpa [exp_half, exp_log hx_pos] using hm,
    by simpa [exp_five_mul_log hx_pos] using hr, hx₁_lower, hL⟩

theorem available (C : Context) : Existence (Support C) := by
  intro P ε hε hε_lt
  obtain ⟨n, h_scale⟩ := P.exists_eventually_isLargeScale C hε hε_lt
  have h_four : 4 ∣ P.q₀ * P.d := Dvd.dvd.mul_right (.trans (by norm_num) P.dvd_q₀) P.d
  have hW : Tendsto (fun x : ℕ ↦ (x : ℝ) ^ (ε / 6)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h_scale, hW.eventually (exists_prime_modEq_one_log_mem _ (n + 7) h_four)]
    with x hx h_window
  simpa only [rpow_div_six_pow_six] using atScale C P hx h_window

/-- To carry a stronger condition A into Star, realize it on the very same projection. -/
theorem existence (C : Context) {A : Admissible}
    (complete : ∀ P D, Support C P D → A P D) : Existence A := by
  intro P ε hε hε_lt
  filter_upwards [available C P hε hε_lt] with x hx
  obtain ⟨D, hD, conditions⟩ := hx
  exact ⟨D, complete P D hD, conditions⟩

end Construction
end
