noncomputable section
namespace Inequality.Isometry

/-- Keep the three form estimates. Supply the projection via the two
local factors and the residual estimates on the finite group. -/
inductive Inputs {s t : ℕ} (W : System s t) (b r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Data W b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (single : ∀ g, ∀ {J : Type} [Fintype J] (y : J → Vec t),
        (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * unit)))
      (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
        LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
        W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ)

theorem Inputs.localBounds {s t : ℕ} {W : System s t} {b r loss unit : ℝ}
    (inputs : Inputs W b r loss unit) (hb : 5 ≤ b) :
    Stabilizers.Inputs W b r loss unit := by
  cases inputs with
  | intro data short single long =>
    exact .intro (data.localData hb) short single long

end Inequality.Isometry

namespace Projection
open Inequality New Estimate

variable [Construction.Fields]

def ProjectorEstimates : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Inequality.Isometry.Inputs W D.b (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem localOfProjectors (inputs : ProjectorEstimates) : LocalEstimates := by
  intro P D hl
  obtain ⟨s, t, W, data⟩ := inputs D hl
  have hb : 5 ≤ Real.exp D.logB := by linarith [Real.add_one_le_exp D.logB]
  exact ⟨s, t, W, data.localBounds hb⟩

end Projection
end

theorem Criterion.fromProjectors
    (inputs : ∃ cutoff, @Projection.ProjectorEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromQuadratic ⟨cutoff, @Projection.localOfProjectors (Quadratic.fields cutoff) estimates⟩

#print axioms Inequality.Isometry.near
#print axioms Projection.localOfProjectors
#print axioms Criterion.fromProjectors
