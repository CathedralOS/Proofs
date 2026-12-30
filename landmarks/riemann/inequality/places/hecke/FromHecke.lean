import HeckeSystem


namespace Inequality.Adic.Hecke
open New Module

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

inductive Inputs (D : @Data P fields) (W : System s t) (f : Family t) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I E : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (action : Isometry.Data (f.system W) D.b S T I)
      (d : Source W f (D.f * D.a * D.logB ^ 3))
      (full : d.full = finrank ℂ S)
      (primes : ∀ l ∈ d.rates.support, (l : ℝ) < D.x₁ ∨ l = D.N)
      (vectors : Short.Source W.integral action.cut E (D.f * D.a * D.logB ^ 3))
      (estimates : Short.Estimates d vectors (D.m * D.totalRemainder) D.x)
      (system : SystemData D W f)

theorem Inputs.comparison {D : @Data P fields} {W : System s t} {f : Family t}
    (h : Inputs D W f) (hl : 45 ≤ D.logB) : Comparison.Inputs D W f := by
  cases h with
  | intro action d full primes vectors estimates system =>
    exact .intro action d full primes vectors estimates (system.comparison hl)

end Inequality.Adic.Hecke

namespace Projection
open New Inequality

def HeckeEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), Adic.Hecke.Inputs D W f

theorem comparisonOfHecke (fields : Construction.Fields) (h : HeckeEstimates fields) :
    ComparisonEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := h D hl
  exact ⟨s, t, W, f, data.comparison hl⟩

theorem heckeCost (fields : Construction.Fields) (h : HeckeEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (200001 / 100000 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  heightCost fields (comparisonOfHecke fields h) D hl

end Projection

theorem Criterion.fromHecke
    (inputs : ∃ cutoff, Projection.HeckeEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromHeightCost
    ⟨cutoff, Projection.comparisonOfHecke (Quadratic.fields cutoff) estimates⟩
