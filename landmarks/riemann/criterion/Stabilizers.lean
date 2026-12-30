noncomputable section
namespace Inequality.Stabilizers

/-- Use the same coordinate system, short forms, prime-index estimates and
    lower covolume bound. Only the global moment is replaced by local data. -/
inductive Inputs {s t : ℕ} (W : System s t) (b r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : LocalData W b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (single : ∀ g, ∀ {J : Type} [Fintype J] (y : J → Vec t),
        (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * unit)))
      (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
        LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
        W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ)

theorem Inputs.moments {s t : ℕ} {W : System s t} {b r loss unit : ℝ}
    (localData : Inputs W b r loss unit) (hb : 7 ≤ b) :
    Spread.Inputs W b r loss unit := by
  cases localData with
  | intro data short single long =>
    exact .intro (data.witness hb) short single long

end Inequality.Stabilizers

namespace Projection
open Inequality New Estimate

variable [Construction.Fields]

def LocalEstimates : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Stabilizers.Inputs W D.b (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem momentsOfLocal (inputs : LocalEstimates) : Moments := by
  intro P D hl
  obtain ⟨s, t, W, data⟩ := inputs D hl
  have hb : 7 ≤ Real.exp D.logB := by linarith [Real.add_one_le_exp D.logB]
  exact ⟨s, t, W, data.moments hb⟩

end Projection
end

theorem Criterion.fromStabilizers [Construction.Fields] (inputs : Projection.LocalEstimates) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromMoments (Projection.momentsOfLocal inputs)

#print axioms Transported.absorb
#print axioms Inequality.Stabilizers.Frames.total
#print axioms Projection.momentsOfLocal
#print axioms Criterion.fromStabilizers
