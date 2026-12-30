import FromChain
import AllowanceWeighted

namespace Inequality.Weighted
open New Real Threshold

-- Use exactly the same short vectors and determinant completion as in
-- Threshold.compare. Only the selection and the resulting index cost change.
theorem comparison {s t : ℕ} {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    {W : System s t} {f : Adic.Family t} (inputs : Short.Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 300001 / 100000 * (D.f * D.a * D.logB ^ 4) := by
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := Threshold.large D hl
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  have pl : 0 ≤ D.logB := by linarith
  cases inputs with
  | intro action d full primes vectors estimates heights =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := heights.estimates hm.ne' (exp_pos _).le (Adic.Ratios.budget D hl)
    have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
      estimates (Short.five D hl)
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := family (by linarith : 2 ≤ D.b) (by linarith : 45 ≤ precision D)
      (space D hl) witness
    have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
    have adapted : Covolume.Bounds d.data D.b D.x₁ (D.logB * e) := by
      rw [show D.logB * e = D.f * D.a * D.logB ^ 4 by unfold e; ring]
      exact bounds.bounds d
    rw [show 300001 / 100000 * (D.f * D.a * D.logB ^ 4) =
      300001 / 100000 * D.logB * e by unfold e; ring]
    refine Covolume.compareFamily (W := f.system W) (L := precision D) (by linarith)
      (show 0 ≤ 5 * e by positivity) ht (completion D hl) short adapted u many
      (Divisibility.fullIndex d.data) ?_ (by positivity) (Weighted.budget D hl hb)
    change 2 * (u.card * (d.full * e)) ≤ _
    linarith only [cost]

end Inequality.Weighted

namespace Projection
open New Inequality Estimate

theorem weighted (fields : Construction.Fields) (h : ChainEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (300001 / 100000 : ℝ) * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨_, _, _, _, data⟩ := h D hl
  exact Weighted.comparison data hl

theorem weightedRemainder (fields : Construction.Fields) (h : ChainEstimates fields) :
    Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  exact (weighted fields h D hL).trans
    ((mul_le_mul_of_nonneg_right (show (300001 / 100000 : ℝ) ≤ D.logB by linarith)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring))

end Projection

theorem Criterion.fromWeighted
    (inputs : ∃ cutoff, Projection.ChainEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied))
    (Projection.weightedRemainder (Quadratic.fields cutoff) estimates)
