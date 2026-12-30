
namespace Remainder

open Complex DirichletCharacter Filter Finset New
open scoped Real

variable {d : ℕ} [Fact d.Prime] {q : ℕ} [NeZero q]

@[local fun_prop]
private theorem analyticEntire {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    AnalyticAt ℂ (entireL χ) s := by
  apply Differentiable.analyticAt
  unfold entireL
  split
  · exact differentiable_LFunctionTrivChar₁ N
  · exact fun z => differentiableAt_LFunction χ z (Or.inr ‹χ ≠ 1›)

private theorem analyticMean {s : ℂ}
    (plain : ∀ ψ : DirichletCharacter ℂ q, entireL ψ s ≠ 0)
    (twist : ∀ ψ : DirichletCharacter ℂ q, entireL (quadTwist ψ d) s ≠ 0) :
    AnalyticAt ℂ (logDerivMean d q) s := by
  unfold logDerivMean
  fun_prop (disch := simp only [plain, twist, ne_eq, not_false_eq_true]) [logDeriv]

private theorem normMean {s : ℂ} {C : ℝ}
    (plain : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL ψ) s‖ ≤ C)
    (twist : ∀ ψ : DirichletCharacter ℂ q, ‖logDeriv (entireL (quadTwist ψ d)) s‖ ≤ C) :
    ‖logDerivMean d q s‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) + 1 := by
  have h : ‖∑ ψ : DirichletCharacter ℂ q, (logDeriv (entireL (quadTwist ψ d)) s -
      logDeriv (entireL ψ) s)‖ ≤ Fintype.card (DirichletCharacter ℂ q) * (2 * C) :=
    (norm_sum_le_of_le univ fun ψ _ => norm_sub_le_of_le (twist ψ) (plain ψ)).trans_eq
      (by simp [← two_mul])
  rw [logDerivMean, norm_div, Complex.norm_natCast]
  have ht : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  exact (div_le_self (norm_nonneg _) ht).trans (norm_sub_le_of_le h norm_one.le)

-- Simultaneously control all characters and their twists, shrinking the
-- zero-free region from exponent 25 to 26 to absorb the finite sum.
theorem meanRegion (region : CharacterRegion) : MeanRegion := by
  intro d _ q _
  let n : ℝ := Fintype.card (DirichletCharacter ℂ q)
  have plain := eventually_all.mpr fun ψ : DirichletCharacter ℂ q => region ψ
  have twist := eventually_all.mpr fun ψ : DirichletCharacter ℂ q => region (quadTwist ψ d)
  filter_upwards [plain, twist, eventually_ge_atTop (8 * n + 2)]
    with l regular twisted hl s hs hn
  have hl' : 2 ≤ l := by linarith [show 0 ≤ n from Nat.cast_nonneg _]
  have ho := one_le_two.trans hl'
  have hr : 1 - 1 / l ^ 25 ≤ s.re := by
    linarith [one_div_pow_le_one_div_pow_of_le ho (show 25 ≤ 26 by norm_num)]
  have half : 1 / 2 ≤ s.re := by
    have hp : 2 ≤ l ^ 25 := hl'.trans (le_self_pow₀ ho (by simp))
    linarith [one_div_le_one_div_of_le two_pos hp]
  obtain ⟨h₀, h₁⟩ := forall_and.mp fun ψ => regular ψ s hr hn
  obtain ⟨t₀, t₁⟩ := forall_and.mp fun ψ => twisted ψ s hr hn
  constructor
  · exact (analyticMean h₀ t₀).differentiableAt.fun_div differentiableAt_id
      (ne_zero_of_re_pos (by linarith))
  · calc
      _ ≤ (n * (2 * (2 * l ^ 25)) + 1) / (1 / 2) := by
        rw [norm_div]
        exact div_le_div₀ (by unfold n; positivity) (normMean h₁ t₁)
          (by norm_num) (half.trans (re_le_norm s))
      _ ≤ (8 * n + 2) * l ^ 25 := by linarith [one_le_pow₀ ho (n := 25)]
      _ ≤ l ^ 26 := by
        rw [pow_succ' l 25]
        exact mul_le_mul_of_nonneg_right hl (by positivity)

theorem measurableMoment (d q : ℕ) [Fact d.Prime] (r : ℕ) :
    Measurable fun v : ℝ => lambdaKSum d q r (Real.exp v) := by
  have hf : Measurable fun v : ℝ => ⌊Real.exp v⌋₊ :=
    (show Monotone (fun v : ℝ => ⌊Real.exp v⌋₊) from
      fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)).measurable
  let partialSum := fun b : ℕ => ∑ i ∈ Icc 1 b, lambdaKResidueClass d q i / i * i ^ r
  exact ((measurable_of_countable partialSum).comp hf).div (by fun_prop)

theorem weighted (tauber : Tauberian) (region : CharacterRegion)
    (transform : Transform) (realAt : RealAtOne) : Estimate.WeightedPNT := by
  intro d _ q _ hd hq B
  let F := fun s : ℂ => logDerivMean d q s / s
  have measurable : Measurable fun v : ℝ => primeRemainder d q (Real.exp v) := by
    unfold primeRemainder
    exact (((measurableMoment d q 0).sub (measurableMoment d q 1)).sub
      (by fun_prop)).sub measurable_const
  have laplace (s : ℂ) (hs : 2 < s.re) : (F s - F 1) / (s - 1) =
      ∫ v in Set.Ioi (0 : ℝ), primeRemainder d q (Real.exp v) * cexp ((1 - s) * v) := by
    rw [transform hd hq hs, realAt hd hq]
    simp only [F, div_one]
  have small := tauber measurable (fun _ _ => localBound) laplace
    (meanRegion region (d := d) (q := q)) B
  filter_upwards [Real.tendsto_log_atTop.eventually small, eventually_gt_atTop 0] with y hy pos
  rwa [Real.exp_log pos] at hy

end Remainder

example : Remainder.Tauberian → Remainder.CharacterRegion →
    Remainder.Transform → Remainder.RealAtOne → Estimate.WeightedPNT := Remainder.weighted
#print axioms Remainder.weighted
