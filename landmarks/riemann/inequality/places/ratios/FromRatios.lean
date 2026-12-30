import Bounds

namespace Inequality.Adic.Ratios
open New Real

inductive Inputs (W : System s t) (f : Family t) (m width : ℕ) (b x r loss unit : ℝ) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Isometry.Data (f.system W) b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (source : Source W f unit)
      (bounds : Bounds W f m width b x loss)

theorem Inputs.adic {s t : ℕ} {W : System s t} {f : Family t} {r loss unit : ℝ}
    {P : Parameters} {fields : Construction.Fields} (D : @Data P fields) (large : 45 ≤ D.logB)
    (inputs : Inputs W f D.m (5 * D.r) D.b D.x₁ r loss unit) :
    Adic.Inputs W f D.b D.x₁ r loss unit := by
  cases inputs with
  | intro data short source bounds =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    exact .intro data short source (bounds.estimates hm.ne' (exp_pos _).le (budget D large))

end Inequality.Adic.Ratios

namespace Projection
open Inequality New

def RatioEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t),
      Adic.Ratios.Inputs W f D.m (5 * D.r) D.b D.x₁ (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

theorem adicOfRatios (fields : Construction.Fields) (inputs : RatioEstimates fields) :
    AdicEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := inputs D hl
  exact ⟨s, t, W, f, data.adic D hl⟩

end Projection

theorem Criterion.fromRatios
    (inputs : ∃ cutoff, Projection.RatioEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromAdicPlaces
    ⟨cutoff, Projection.adicOfRatios (Quadratic.fields cutoff) estimates⟩
