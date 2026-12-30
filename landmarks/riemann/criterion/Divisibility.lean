noncomputable section
namespace Inequality.Divisibility

/-- Realize each local index by a matrix over its subring of complex numbers.
The short and long estimates still refer to the same system. -/
inductive Inputs {s t : ℕ} (W : System s t) (b r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Isometry.Data W b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (divisibility : Data W unit)
      (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
        LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
        W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ)

theorem Inputs.projectors {s t : ℕ} {W : System s t} {b r loss unit : ℝ}
    (inputs : Inputs W b r loss unit) : Isometry.Inputs W b r loss unit := by
  cases inputs with
  | intro data short divisibility long =>
    exact .intro data short (single divisibility) long

end Inequality.Divisibility

namespace Projection
open Inequality New Estimate

variable [Construction.Fields]

def DivisibilityEstimates : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Inequality.Divisibility.Inputs W D.b (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem projectorsOfDivisibility (inputs : DivisibilityEstimates) : ProjectorEstimates := by
  intro P D hl
  obtain ⟨s, t, W, data⟩ := inputs D hl
  exact ⟨s, t, W, data.projectors⟩

end Projection
end

theorem Criterion.fromDivisibility
    (inputs : ∃ cutoff, @Projection.DivisibilityEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromProjectors
    ⟨cutoff, @Projection.projectorsOfDivisibility (Quadratic.fields cutoff) estimates⟩

#print axioms Inequality.Divisibility.single
#print axioms Projection.projectorsOfDivisibility
#print axioms Criterion.fromDivisibility
