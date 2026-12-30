noncomputable section
namespace Projection
open Inequality New Estimate Real

variable (fields : Construction.Fields)

def MatchedEstimates : Prop :=
  ∀ {P : Parameters} (D : @Data P fields), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Inequality.Covolume.Matched W D.b D.x₁ (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem sharp10 (inputs : @MatchedEstimates fields) {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 10 * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨s, t, W, data⟩ := inputs D hl
  rw [show (D.f : ℝ) * D.a * D.logB ^ 4 = D.logB * (D.f * D.a * D.logB ^ 3) by ring] at data ⊢
  exact Covolume.comparison10 hl (twoUnits fields D hl) (Covolume.room D hl) data

theorem remainder10 (inputs : @MatchedEstimates fields) : Star (large (@Realized fields)) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  apply (sharp10 fields inputs D hL).trans
  exact (mul_le_mul_of_nonneg_right (show 10 ≤ D.logB by linarith)
    (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring)

end Projection
end

theorem Criterion.fromMatchedDimension
    (inputs : ∃ cutoff, @Projection.MatchedEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let := Quadratic.fields cutoff
  exact Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied)) (Projection.remainder10 (Quadratic.fields cutoff) estimates)

#print axioms Transported.joint_cost
#print axioms Inequality.Covolume.budget9Fails
#print axioms Projection.sharp10
#print axioms Criterion.fromMatchedDimension
