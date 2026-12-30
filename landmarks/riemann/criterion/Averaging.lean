noncomputable section
namespace Inequality.Spread

/-- Retain the short, index and long-form obligations. Replace the translate
    selection bound with an action and the two moment estimates. -/
inductive Inputs {s t : ℕ} (W : System s t) (b r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T : Type}
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (w : Witness W b S T)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
        (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * unit)))
      (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
        LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
        W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ)

end Inequality.Spread

namespace Projection
open Inequality New Estimate

variable [Construction.Fields]

def Moments : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Spread.Inputs W D.b (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem sharp21 (h : Moments) {P : Parameters} (D : Data P) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 21 * (D.f * D.a * D.logB ^ 4) := by
  obtain ⟨s, t, W, input⟩ := h D hl
  rw [show (D.f : ℝ) * D.a * D.logB ^ 4 = D.logB * (D.f * D.a * D.logB ^ 3) by ring] at input ⊢
  have pl : 0 ≤ D.logB := by linarith
  cases input with
  | intro w short single long =>
    exact Spread.comparison21 hl (by positivity) w short single long

theorem averaged (h : Moments) : Star (large Realized) := by
  rintro P d ⟨⟨D, rfl⟩, hl⟩
  rw [remainder, population]
  change D.m * D.totalRemainder ≤ D.f * D.a * D.logB ^ 5
  have hL : 45 ≤ D.logB := hl
  apply (sharp21 h D hL).trans
  exact (mul_le_mul_of_nonneg_right (show 21 ≤ D.logB by linarith)
    (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 4)).trans_eq (by ring)

end Projection
end

theorem Criterion.fromMoments [Construction.Fields] (moments : Projection.Moments) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromArithmetic (Inequality.large Projection.Realized)
    (Inequality.existsLarge (Projection.available Projection.supplied)) (Projection.averaged moments)

#print axioms Transported.contract
#print axioms Projection.sharp21
#print axioms Criterion.fromMoments
