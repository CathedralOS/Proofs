import Reach
import Deficit

noncomputable section
namespace Inequality.Weighted
open Real Module Spread
-- At rank zero the projection vanishes. Near-isometry on the full
-- source already contradicts this, without a separate selection.
private theorem positive {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b : ℝ} (hb : 2 ≤ b) (w : Witness W b S T) : 0 < t := by
  by_contra! zero
  have dim : finrank ℂ (LinearMap.range w.pr) = 0 := by
    simpa [Vec, Nat.eq_zero_of_le_zero zero] using w.basis.finrank_eq
  have vanish := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp dim)
  have full := w.near ⊤
  rw [finrank_top, vanish, LinearMap.zero_comp, LinearMap.zero_comp,
    New.hilbertSchmidtNorm, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at full
  have rate : (8 * b ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  exact (not_le_of_gt (sub_pos.mpr (mul_lt_of_lt_one_left
    (show (0 : ℝ) < finrank ℂ S by exact_mod_cast w.positive) rate))) full


def overhead : ℝ := 500001 / 500000

-- Round the required number of translates up. The first step starting
-- from zero implies rate ≤ 2 even when the full source exceeds the target.
theorem family {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {b H : ℝ} (hb : 2 ≤ b) (hH : 45 ≤ H) (space : 1000000 * exp H ^ 2 ≤ b ^ 2)
    (w : Witness W b S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * finrank ℂ S ≤ overhead * t * (2 * H + 2) ∧
      (1 - 4 / exp H ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have ht := positive hb w
  have tp : (0 : ℝ) < t := by exact_mod_cast ht
  have hp := w.positive
  let a : ℝ := 999999 / 1000000 * finrank ℂ S / (t : ℝ)
  have pos : 0 < a := by unfold a; positivity
  have choose := step hb (exp_pos H) space ht w
  have cap : a ≤ 2 := by
    obtain ⟨g, bound⟩ := choose ⊥
    simp only [gap, finrank_bot, Nat.cast_zero, sub_zero] at bound
    have dim : (finrank ℂ ↥(⊥ ⊔ (W.maps g).range) : ℝ) ≤ t := by
      exact_mod_cast (show finrank ℂ ↥(⊥ ⊔ (W.maps g).range) ≤ t by
        simpa [Vec] using Submodule.finrank_le (⊥ ⊔ (W.maps g).range))
    have tiny : (t : ℝ) / exp H ^ 2 ≤ t / 2 :=
      div_le_div_of_nonneg_left tp.le (by norm_num) (by nlinarith [add_one_le_exp H])
    apply le_of_mul_le_mul_right _ tp
    unfold a at *
    linarith only [bound, dim, mul_le_mul_of_nonneg_left tiny pos.le]
  let l := ⌈2 * H / a⌉₊
  have low : 2 * H ≤ l * a := (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have high : (l : ℝ) * a ≤ 2 * H + 2 := by
    have rounded : (l : ℝ) < 2 * H / a + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith) pos.le)
    linarith only [cap, (lt_div_iff₀ pos).mp (show (l : ℝ) - 1 < 2 * H / a by linarith)]
  obtain ⟨u, card, decay⟩ := iterate W.maps choose l
  refine ⟨ht, u, ?_, ?_⟩
  · have price : (finrank ℂ S : ℝ) ≤ overhead * t * a := by
      unfold a overhead
      field_simp
      linarith only [Nat.cast_nonneg (α := ℝ) (finrank ℂ S)]
    have cost : 0 ≤ overhead := by unfold overhead; norm_num
    calc
      _ ≤ (l : ℝ) * (overhead * t * a) := mul_le_mul (Nat.cast_le.mpr card) price
        (by positivity) (by positivity)
      _ = overhead * t * (l * a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left high (by positivity)
  · have shrunk : exp (-(l * a)) ≤ 1 / exp H ^ 2 := by
      refine (exp_le_exp.mpr (neg_le_neg low)).trans_eq ?_
      rw [exp_neg, two_mul, exp_add, sq, one_div]
    have small := decay.trans (mul_le_mul_of_nonneg_right shrunk tp.le)
    unfold gap at small
    rw [show (1 - 4 / exp H ^ 2) * t = (t : ℝ) - t / exp H ^ 2 - 3 * (1 / exp H ^ 2 * t) by ring]
    have positive : 0 ≤ 1 / exp H ^ 2 * t := by positivity
    linarith only [small, positive]

end Inequality.Weighted
end
