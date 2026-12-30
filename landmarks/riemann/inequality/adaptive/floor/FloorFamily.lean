import AdaptiveFamily

noncomputable section
namespace Inequality.Adaptive
open New Real Module Submodule LinearMap Spread

/-- Spend the factor three available between the iteration goal and the
    requested rank. This absorbs a whole missing iterate. -/
theorem floor_count {H a : ℝ} (hH : 45 ≤ H) (pos : 0 < a) (cap : a ≤ 101 / 100) :
    ∃ l : ℕ, (l : ℝ) * a ≤ 2 * H * rate (32 * H) ∧
      exp (-(l * a)) ≤ 3 / exp H ^ 2 := by
  have h : 0 < H := by linarith
  let x := 2 * H - 1 / 32
  have price : 2 * H * rate (32 * H) = x := by unfold x rate; field_simp
  let l := ⌊x / a⌋₊
  have high : (l : ℝ) * a ≤ x := (le_div_iff₀ pos).mp
    (Nat.floor_le (div_nonneg (by unfold x; linarith) pos.le))
  have low : x < (l + 1 : ℝ) * a := (div_lt_iff₀ pos).mp (Nat.lt_floor_add_one _)
  refine ⟨l, high.trans_eq price.symm, ?_⟩
  rw [le_div_iff₀ (by positivity), sq, ← exp_add, ← exp_add]
  have room : exp (1 / 20) ≤ 20 / 19 := by
    have h' := add_one_le_exp (-(1/20))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at h'
    linarith
  calc
    _ ≤ exp (1 + 1 / 20) := exp_le_exp.mpr (by unfold x at low; linarith)
    _ = exp 1 * exp (1 / 20) := exp_add _ _
    _ ≤ 2.72 * (20 / 19) := mul_le_mul (exp_one_lt_d9.le.trans (by norm_num))
      room (exp_pos _).le (by norm_num)
    _ ≤ 3 := by norm_num

theorem floor_family {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b H : ℝ} (hb : 2 ≤ b) (hH : 45 ≤ H) (space : 32 * H * exp H ^ 2 ≤ b ^ 2)
    (w : Witness W b S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * finrank ℂ S ≤ t * (2 * H) ∧
      (1 - 4 / exp H ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have ht := positive hb w
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hp := w.positive
  have hr : 0 < rate (32 * H) := div_pos (by linarith) (by linarith)
  let a : ℝ := rate (32 * H) * finrank ℂ S / (t : ℝ)
  have pos : 0 < a := by unfold a; positivity
  have choose := step hb (by linarith : 45 ≤ 32 * H) (exp_pos H) space ht w
  have cap : a ≤ 101 / 100 := by
    obtain ⟨g, bound⟩ := choose ⊥
    simp only [gap, finrank_bot, Nat.cast_zero, sub_zero] at bound
    have dim : (finrank ℂ ↥(⊥ ⊔ (W.maps g).range) : ℝ) ≤ t := by
      exact_mod_cast (show finrank ℂ ↥(⊥ ⊔ (W.maps g).range) ≤ t by
        simpa [Vec] using Submodule.finrank_le (⊥ ⊔ (W.maps g).range))
    have tiny : (t : ℝ) / exp H ^ 2 ≤ t / 101 :=
      div_le_div_of_nonneg_left tp.le (by norm_num) (by nlinarith [add_one_le_exp H])
    apply le_of_mul_le_mul_right _ tp
    unfold a at *
    linarith only [bound, dim, mul_le_mul_of_nonneg_left tiny pos.le]
  obtain ⟨l, high, shrunk⟩ := floor_count hH pos cap
  obtain ⟨u, card, decay⟩ := Weighted.iterate W.maps choose l
  refine ⟨ht, u, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (Nat.cast_nonneg _)).trans ?_
    apply le_of_mul_le_mul_right _ hr
    unfold a at high
    rw [← mul_div_assoc, div_le_iff₀ tp] at high
    linarith only [high]
  · have small := decay.trans (mul_le_mul_of_nonneg_right shrunk tp.le)
    unfold gap at small
    rw [show (1 - 4 / exp H ^ 2) * t = (t : ℝ) - t / exp H ^ 2 - 3 / exp H ^ 2 * t by ring]
    linarith only [small]

end Inequality.Adaptive
end
