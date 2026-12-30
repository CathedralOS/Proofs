noncomputable section
namespace Inequality.Covolume

inductive Inputs {s t : ℕ} (W : System s t) (b x r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Isometry.Data W b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (divisibility : Divisibility.Data W unit)
      (bounds : Bounds divisibility b x loss)

theorem Inputs.divisibility {s t : ℕ} {W : System s t} {b x r loss unit : ℝ}
    (inputs : Inputs W b x r loss unit) (hb : 0 < b)
    (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b) (charges : 2 * b ≤ loss) :
    Divisibility.Inputs W b r loss unit := by
  cases inputs with
  | intro data short divisibility bounds =>
    refine .intro data short divisibility ?_
    intro n y δ c independent many index small
    refine le_trans ?_ (long bounds hb room charges independent many index small)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end Inequality.Covolume

namespace Projection
open Inequality New
variable [Construction.Fields]

def CovolumeEstimates : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Inequality.Covolume.Inputs W D.b D.x₁ (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem divisibilityOfCovolume (inputs : CovolumeEstimates) : DivisibilityEstimates := by
  intro P D hl
  obtain ⟨s, t, W, data⟩ := inputs D hl
  exact ⟨s, t, W, data.divisibility (Real.exp_pos D.logB)
    (Covolume.room D hl) (Covolume.two_charges D hl)⟩

end Projection
end

theorem Criterion.fromCovolume
    (inputs : ∃ cutoff, @Projection.CovolumeEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromDivisibility
    ⟨cutoff, @Projection.divisibilityOfCovolume (Quadratic.fields cutoff) estimates⟩

#print axioms Transported.recover_height
#print axioms Inequality.Covolume.Valuations.formula
#print axioms Inequality.Covolume.long
#print axioms Criterion.fromCovolume
