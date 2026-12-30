import FromChain
import Selection

namespace Inequality.Threshold
open New Real

-- Choose a smaller family. The higher completion cost is paid for by
-- actual room in the determinant bound; the short side costs only 5e.
theorem compare {s t : ℕ} {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    {W : System s t} {f : Adic.Family t} (inputs : Short.Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤
      (D.logB + 8 * precision D + 5) * (D.f * D.a * D.logB ^ 3) := by
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := large D hl
  have hp' : D.logB ≤ 2 * precision D := by
    have hx : 0 ≤ D.logX₁ := by
      have logL := log_nonneg (show 1 ≤ D.logB by linarith)
      linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁]
    unfold precision
    linarith
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  cases inputs with
  | intro action d full primes vectors estimates heights =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := heights.estimates hm.ne' (exp_pos _).le (Adic.Ratios.budget D hl)
    have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
      estimates (Short.five D hl)
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Spread.fullCount (by linarith : 45 ≤ precision D)
      (relax (below D hl) witness)
    have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
    have adapted : Covolume.Bounds d.data D.b D.x₁ (D.logB * e) := by
      rw [show D.logB * e = D.f * D.a * D.logB ^ 4 by unfold e; ring]
      exact bounds.bounds d
    have pl : 0 ≤ D.logB := by linarith
    have ph : 0 ≤ precision D := by linarith
    refine Covolume.compareFamily (W := f.system W) (L := precision D) (by linarith)
      (show 0 ≤ 5 * e by positivity) ht (completion D hl) short adapted u many
      (Divisibility.fullIndex d.data) ?_ (by positivity) (budget hp hp' he hb)
    change 2 * (u.card * (d.full * e)) ≤ _
    linarith only [cost]

end Inequality.Threshold

namespace Projection
open New Inequality Estimate

theorem tuned (fields : Construction.Fields) (h : ChainEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (500001 / 100000 : ℝ) * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨s, t, W, f, data⟩ := h D hl
  have pl : 0 ≤ D.logB := by linarith
  exact (Threshold.compare data hl).trans
    ((mul_le_mul_of_nonneg_right (Threshold.coefficient D hl)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3)).trans_eq (by ring))

theorem tunedRemainder (fields : Construction.Fields) (h : ChainEstimates fields) :
    Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  exact (tuned fields h D hL).trans
    ((mul_le_mul_of_nonneg_right (show (500001 / 100000 : ℝ) ≤ D.logB by linarith)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring))

end Projection

theorem Criterion.fromThreshold
    (inputs : ∃ cutoff, Projection.ChainEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied))
    (Projection.tunedRemainder (Quadratic.fields cutoff) estimates)
