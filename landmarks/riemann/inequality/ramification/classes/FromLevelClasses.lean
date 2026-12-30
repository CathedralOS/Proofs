import FromClasses
import ActualResidues

namespace Projection
open New Inequality

/-- Specialize all scalar coordinates to the actual prime ideals dividing
    the chosen factor of N. The cutoff is fixed across the family. -/
def LevelEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.AtFields D hl (Quadratic.Level.residue D) (Quadratic.Level.card D)

theorem classesOfLevel (cutoff : Parameters → ℝ) (h : LevelEstimates cutoff) :
    ClassEstimates (Quadratic.fields cutoff) := by
  intro P D hl
  exact .intro (Quadratic.Level.residue D) (Quadratic.Level.card D) (h D hl)

theorem levelCost (cutoff : Parameters → ℝ) (h : LevelEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) := by
  intro P D hl
  exact classCost _ (classesOfLevel cutoff h) D hl

end Projection

theorem Criterion.fromLevelClasses (inputs : ∃ cutoff, Projection.LevelEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromClasses ⟨cutoff, Projection.classesOfLevel cutoff estimates⟩
