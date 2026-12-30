import FromComparison
import Weighted

noncomputable section
namespace Inequality.Adic.Comparison
open New Real Module Finset Ratios Threshold

variable {s t : ℕ} {W : System s t} {f : Family t} {P : Parameters}
  {fields : Construction.Fields} {D : @Data P fields}

-- Use the actual cost of the compression estimates, before the
-- weakening to f a L⁴ in the general short-vector interface.
def SystemData.tight (d : SystemData D W f) (hl : 45 ≤ D.logB) :
    Ratios.Bounds W f D.m (5 * D.r) D.b D.x₁ (9 * (D.f * D.a * D.logB ^ 3)) where
  toPairing := d.toPairing
  positive := d.positive
  injective := d.injective
  fixed := d.fixed
  short := d.short
  turn := d.turn
  factor := d.factor
  lifts := {
    base := d.base
    det := d.det
    chain := d.chain
    factor := d.volume
    single := by
      intro j hj
      apply increase ((d.operators j hj).compression.height (Nat.cast_nonneg _))
      rw [d.main]
      exact mul_le_mul_of_nonneg_left (nineUnits D hl d.direction) (Nat.cast_nonneg _) }

theorem payment (hl : 45 ≤ D.logB) {e : ℝ} (hb : 2 * D.b ≤ e) :
    5 * e + 9 * e + 2 * D.b + 2 * Weighted.overhead * (2 * precision D + 2) * e ≤
      (1 - 4 / exp (precision D) ^ 2) * (200001 / 100000 * D.logB * e) := by
  have h : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have enough : 9 + 7 + 2 * Weighted.overhead * (2 * precision D + 2) ≤
      200001 / 100000 * D.logB := by
    unfold precision Weighted.overhead
    linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB]
  have ph := Threshold.large D hl
  have share : 0 ≤ 1 - 4 / exp (precision D) ^ 2 := by
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [add_one_le_exp (precision D)]
  have he : 0 ≤ e := by linarith [show 0 < D.b from exp_pos _]
  have total := (Weighted.reserve ph (by linarith : 9 ≤ 2 * precision D)).trans
    (mul_le_mul_of_nonneg_left enough share)
  rw [← mul_assoc]
  linarith only [mul_le_mul_of_nonneg_right total he, hb]

theorem Inputs.estimate (inputs : Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 200001 / 100000 * (D.f * D.a * D.logB ^ 4) := by
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := Threshold.large D hl
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  have pl : 0 ≤ D.logB := by linarith
  cases inputs with
  | intro action d full primes vectors estimates system =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := (system.tight hl).estimates hm.ne' (exp_pos _).le (Ratios.budget D hl)
    have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
      estimates (Short.five D hl)
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Weighted.family (by linarith : 2 ≤ D.b)
      (by linarith : 45 ≤ precision D) (Weighted.space D hl) witness
    have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
    rw [show 200001 / 100000 * (D.f * D.a * D.logB ^ 4) =
      200001 / 100000 * D.logB * e by unfold e; ring]
    refine Covolume.compareFamily (W := f.system W) (L := precision D) (by linarith)
      (show 0 ≤ 5 * e by positivity) ht (completion D hl) short (bounds.bounds d) u many
      (Divisibility.fullIndex d.data) ?_ (by positivity) (payment hl hb)
    change 2 * (u.card * (d.full * e)) ≤ _
    linarith only [cost]

end Inequality.Adic.Comparison
end

namespace Projection
open New Inequality Estimate

theorem heightCost (fields : Construction.Fields) (h : ComparisonEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (200001 / 100000 : ℝ) * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨_, _, _, _, data⟩ := h D hl
  exact data.estimate hl

theorem heightCostRemainder (fields : Construction.Fields) (h : ComparisonEstimates fields) :
    Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  exact (heightCost fields h D hL).trans
    ((mul_le_mul_of_nonneg_right (show (200001 / 100000 : ℝ) ≤ D.logB by linarith)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring))

end Projection

theorem Criterion.fromHeightCost
    (inputs : ∃ cutoff, Projection.ComparisonEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied))
    (Projection.heightCostRemainder (Quadratic.fields cutoff) estimates)
