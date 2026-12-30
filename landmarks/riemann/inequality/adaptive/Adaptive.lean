import AdaptiveCost

noncomputable section
namespace Inequality.Adaptive
open New Real Threshold

def coefficient : ℝ := 2 + 1 / 10 ^ 50

-- Bootstrapping y ≥ 10⁸ log L and log L ≥ 6 log y twice
-- gives y ≥ 13.8 · 10⁹, with y = log x₁ and L = log b.
private theorem bootstrap {y L : ℝ} (hl : 45 ≤ L)
    (low : 10 ^ 8 * log L ≤ y) (high : 6 * log y ≤ log L) :
    13800000000 ≤ y := by
  have h : 1 ≤ log L := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have hy : 10 ^ 8 ≤ y := by linarith
  have pos : 0 < y := by linarith
  have step (n : ℕ) (bound : (2.72 : ℝ) ^ n ≤ y) : 6 * 10 ^ 8 * n ≤ y := by
    have logBound : (n : ℝ) ≤ log y := by
      rw [le_log_iff_exp_le pos, ← mul_one (n : ℝ), exp_nat_mul]
      exact (pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) n).trans bound
    linarith only [logBound, low, high]
  have first := step 18 (by norm_num; linarith only [hy])
  have second := step 23 (by norm_num at first ⊢; linarith only [first])
  norm_num at second
  exact second

theorem rounding {P : Parameters} {fields : Construction.Fields}
    (D : @Data P fields) (hl : 45 ≤ D.logB) :
    4 * precision D + 23 ≤ coefficient * D.logB := by
  have hy : 13800000000 ≤ D.logX₁ :=
    bootstrap hl (by linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁]) D.log_logX₁_le_log_logB
  have pos : 0 < D.logX₁ := by linarith
  have power : D.logX₁ ^ 6 ≤ D.logB := by
    rw [← log_le_log_iff (by positivity) (by linarith), log_pow]
    norm_num
    exact D.log_logX₁_le_log_logB
  have lifted := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy 5) pos.le
  unfold precision coefficient
  linarith only [lifted, power, hy]

end Inequality.Adaptive
end

namespace Projection
open New Inequality Estimate

theorem adaptive (fields : Construction.Fields) (h : HeckeEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ Adaptive.coefficient * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨_, _, _, _, data⟩ := h D hl
  have hL : 0 < D.logB := by linarith
  refine (Adaptive.estimate data hl).trans ?_
  exact (mul_le_mul_of_nonneg_right (Adaptive.rounding D hl)
    (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3)).trans_eq (by ring)

theorem adaptiveRemainder (fields : Construction.Fields) (h : HeckeEstimates fields) :
    Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  exact (adaptive fields h D hL).trans
    ((mul_le_mul_of_nonneg_right (show Adaptive.coefficient ≤ D.logB by unfold Adaptive.coefficient; linarith)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring))

end Projection

theorem Criterion.fromAdaptive
    (inputs : ∃ cutoff, Projection.HeckeEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied))
    (Projection.adaptiveRemainder (Quadratic.fields cutoff) estimates)
