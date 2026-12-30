
namespace Estimate

open Real Filter New

private theorem weightedSum (r m q w u M Q L U : ℝ)
    (h : r ≤ m + q + w * u)
    (hm : m ≤ M) (hq : q ≤ Q) (hw : w ≤ L) (hu : u ≤ U) (pw : 0 ≤ w) (pU : 0 ≤ U) :
    r ≤ M + Q + L * U :=
  Transported.weighted_sum ℝ (· ≤ ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ _ => add_le_add)
    0 r m q w u M Q L U
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
    h hm hq hw hu pw pU

-- The parameter conditions suffice for the weighted prime number theorem.
theorem exponential (pnt : WeightedPNT) : Exponential := by
  intro P ε he
  have hd : P.d ≠ 2 := by
    have h : 18480 ∣ 2 * (P.d + 1) := P.dvd_q₀.trans P.q₀_dvd_and_not_dvd.1
    omega
  have hq : P.q₀.Coprime P.d := by
    rw [Nat.coprime_comm, P.d_prime.coprime_iff_not_dvd]
    intro bad
    have h := P.d_prime.dvd_mul.mp (bad.trans P.q₀_dvd_and_not_dvd.1)
    rcases h with h | h
    · exact hd ((Nat.prime_dvd_prime_iff_eq P.d_prime Nat.prime_two).mp h)
    · exact P.d_prime.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp h)
  obtain ⟨B, hb⟩ := exists_nat_ge (24 / ε)
  obtain ⟨Y, threshold⟩ := eventually_atTop.mp
    ((pnt hd hq B).and (pnt hd (Nat.coprime_one_left _) B))
  have large : ∀ᶠ x : ℕ in atTop, Y ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop Y
  filter_upwards [large, eventually_ge_atTop 1] with x hx one l hl
  have ho : 1 ≤ (x : ℝ) := by exact_mod_cast one
  have hp := one_pos.trans_le ho
  have hb' : -(ε / 12 * B) ≤ -2 := by linarith [(div_le_iff₀ he).mp hb]
  have h : 1 / log (exp l) ^ B ≤ (x : ℝ) ^ (-2 : ℝ) := by
    rw [log_exp]
    calc
      _ ≤ 1 / ((x : ℝ) ^ (ε / 12)) ^ B :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hl _)
      _ = (x : ℝ) ^ (-(ε / 12 * B)) := by
        rw [← rpow_mul_natCast hp.le, rpow_neg hp.le, one_div]
      _ ≤ _ := rpow_le_rpow_of_exponent_le ho hb'
  obtain ⟨hq', h1⟩ := threshold (exp l) (by linarith [add_one_le_exp l])
  exact ⟨hq'.trans h, h1.trans h⟩

variable {A : Admissible}

theorem available (data : Existence A) : Available A := by
  intro P ε he small
  have two : ∀ᶠ x : ℕ in atTop, (2 : ℝ) ≤ (x : ℝ) ^ (ε / 12) :=
    ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  filter_upwards [data P he small, two, eventually_ge_atTop 1]
    with x ⟨D, ok, hx, _, _, hm, _, hl, hb⟩ ht ho
  have ho' : 1 ≤ (x : ℝ) := by exact_mod_cast ho
  refine ⟨D, ok, D.exp_logX.trans (by rw [hx]), ?_, ?_, ?_⟩
  · linarith [hb.2, one_le_rpow ho' he.le]
  · rw [← sqrt_eq_rpow]
    exact hm.1.2
  · have eq : (x : ℝ) ^ (ε / 6) = (x : ℝ) ^ (ε / 12) * (x : ℝ) ^ (ε / 12) := by
      rw [← rpow_add (one_pos.trans_le ho')]
      ring_nf
    nlinarith

private theorem counts {P : Parameters} (D : Scales P) : 0 < D.logB ∧ 0 < (D.countB : ℝ) := by
  have pos : (0 : ℝ) < D.countA := by
    unfold Scales.countA towerDeg
    positivity
  have h := pos.trans_le D.towerDeg_le_card_bPlaces_mul
  have hlog := pos_of_mul_pos_right h (Nat.cast_nonneg _)
  exact ⟨hlog, (mul_pos_iff_of_pos_right hlog).mp h⟩

-- Normalize the star inequality, keeping the sign of the term at modulus one.
theorem remainderBound (star : Star A) : RemainderBound A := by
  intro P D ok
  obtain ⟨hlog, hb⟩ := counts D
  have hm := (exp_pos _).trans_le D.m_mem.1
  have ha : 0 < (D.a : ℝ) := by
    rw [Scales.a, Nat.cast_mul, ← D.exp_logX, ← D.exp_logB]
    positivity
  have ratio : (D.countA : ℝ) / D.countB ≤ D.logB :=
    (div_le_iff₀' hb).mpr D.towerDeg_le_card_bPlaces_mul
  refine weightedSum _ (D.totalRemainder / (D.a * (D.countB : ℝ)))
    (primeRemainder P.d P.q₀ D.x₁) (D.countA / (D.countB : ℝ))
    (-primeRemainder P.d 1 D.x₁) _ _ _ _ ?_ ?_
    (le_abs_self _) ratio (neg_le_abs _) (by positivity) (abs_nonneg _)
  · apply le_of_eq
    rw [Scales.totalRemainder]
    field_simp
    ring
  · have h := (le_div_iff₀' hm).mpr (star D ok)
    calc
      _ ≤ _ := div_le_div_of_nonneg_right h (by positivity : 0 ≤ D.a * (D.countB : ℝ))
      _ = P.q₀.totient * (D.countA / (D.countB : ℝ) * D.logB ^ 5) / D.m := by
        rw [Scales.f, Nat.cast_mul]
        field_simp
      _ ≤ _ := by
        rw [pow_succ' D.logB 5]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ratio (by positivity)) (Nat.cast_nonneg _)) hm.le

-- The two errors must be bounded at the same cutoff, for the same admissible data.
theorem integerAtScales (data : Available A) (bound : RemainderBound A)
    (small : Exponential) : IntegerEstimate := by
  intro P ε he cap
  filter_upwards [data P he cap, small P he, eventually_ge_atTop 1]
    with x ⟨D, ok, hx, hb, hm, hl⟩ errors one
  have ho : 1 ≤ (x : ℝ) := by exact_mod_cast one
  have hp := one_pos.trans_le ho
  obtain ⟨hq, h1⟩ := errors D.logX₁ hl
  have pos := (counts D).1
  have eq : ((x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) = (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_mul_natCast hp.le, ← rpow_sub hp]
    ring_nf
  have inv : (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) :=
    rpow_le_rpow_of_exponent_le ho (by linarith)
  have mul : (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) ≤ (x : ℝ) ^ (-1 / 2 + 6 * ε) := by
    rw [← rpow_add hp]
    exact rpow_le_rpow_of_exponent_le ho (by linarith)
  calc
    primeRemainder P.d P.q₀ x = primeRemainder P.d P.q₀ D.x := by rw [hx]
    _ ≤ P.q₀.totient * (2 * (x : ℝ) ^ ε) ^ 6 / (x : ℝ) ^ (1 / 2 : ℝ) + (x : ℝ) ^ (-2 : ℝ) +
        2 * (x : ℝ) ^ ε * (x : ℝ) ^ (-2 : ℝ) := by
      refine weightedSum _ _ _ _ _ _ _ _ _ (bound D ok) ?_ hq hb h1 pos.le (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ pos.le hb 6) (Nat.cast_nonneg _)) (by positivity) hm
    _ ≤ _ := by
      rw [mul_pow, mul_div_assoc, mul_div_assoc, eq]
      linarith

theorem integer (data : Existence A) (star : Star A) (pnt : WeightedPNT) : IntegerEstimate :=
  integerAtScales (available data) (remainderBound star) (exponential pnt)

end Estimate

example (A : Estimate.Admissible) :
    Estimate.Existence A → Estimate.Star A → Estimate.WeightedPNT → New.IntegerEstimate :=
  Estimate.integer
#print axioms Transported.weighted_sum
#print axioms Estimate.integer
