import Realization

namespace Projection
open Inequality New

def AdicEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t),
      Adic.Inputs W f D.b D.x₁ (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem covolumeOfAdic (fields : Construction.Fields) (inputs : AdicEstimates fields) :
    @CovolumeEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := inputs D hl
  exact ⟨s, t, f.system W, data.covolume⟩

end Projection

theorem Criterion.fromAdicPlaces
    (inputs : ∃ cutoff, Projection.AdicEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromCovolume
    ⟨cutoff, Projection.covolumeOfAdic (Quadratic.fields cutoff) estimates⟩
