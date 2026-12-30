noncomputable section
namespace Projection
open Inequality New Estimate Real

variable (fields : Construction.Fields)

theorem twoUnits {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    2 * D.b ≤ D.f * D.a * D.logB ^ 3 := by
  have hf : 1 ≤ (D.f : ℝ) := by
    exact_mod_cast (show 0 < D.f from Fintype.card_pos)
  have hx : 1 ≤ D.x := by
    rw [Data.x, D.exp_logX]
    exact_mod_cast (show 0 < D.natX by exact_mod_cast (exp_pos D.logX).trans_eq D.exp_logX)
  have ha : D.b ≤ D.a := by
    rw [D.cast_a]
    exact le_mul_of_one_le_left (exp_pos _).le hx
  have big : 2 ≤ D.logB ^ 3 := by
    have : (45 : ℝ) ^ 3 ≤ D.logB ^ 3 := by gcongr
    linarith
  rw [mul_comm (2 : ℝ)]
  exact mul_le_mul (ha.trans (le_mul_of_one_le_left D.a_pos.le hf)) big
    (by norm_num) (by positivity)

theorem sharp18 (inputs : @CovolumeEstimates fields) {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 18 * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨s, t, W, data⟩ := inputs D hl
  rw [show (D.f : ℝ) * D.a * D.logB ^ 4 = D.logB * (D.f * D.a * D.logB ^ 3) by ring] at data ⊢
  have hb : D.b ≤ D.f * D.a * D.logB ^ 3 := by
    linarith only [twoUnits fields D hl, show 0 < D.b from exp_pos D.logB]
  exact Covolume.comparison18 hl hb (Covolume.room D hl) data

theorem remainder18 (inputs : @CovolumeEstimates fields) : Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  apply (sharp18 fields inputs D hL).trans
  exact (mul_le_mul_of_nonneg_right (show 18 ≤ D.logB by linarith)
    (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring)

end Projection
end

theorem Criterion.fromSharpRemainder
    (inputs : ∃ cutoff, @Projection.CovolumeEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied)) (Projection.remainder18 (Quadratic.fields cutoff) estimates)

#print axioms Transported.deduct
#print axioms Inequality.Covolume.budget17Fails
#print axioms Projection.sharp18
#print axioms Criterion.fromSharpRemainder
