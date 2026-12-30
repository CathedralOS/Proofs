import Projection
import Dimension

namespace Inequality.Short
open Real New Module

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

-- Use one cut for the spread witness and the integral source. Use one
-- normalization for the local index and the archimedean estimate.
inductive Inputs (D : @Data P fields) (W : System s t) (f : Adic.Family t) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I E : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (action : Isometry.Data (f.system W) D.b S T I)
      (d : Adic.Source W f (D.f * D.a * D.logB ^ 3))
      (full : d.full = finrank ℂ S)
      (primes : ∀ l ∈ d.rates.support, (l : ℝ) < D.x₁ ∨ l = D.N)
      (vectors : Source W.integral action.cut E (D.f * D.a * D.logB ^ 3))
      (estimates : Estimates d vectors (D.m * D.totalRemainder) D.x)
      (heights : Adic.Ratios.Bounds W f D.m (5 * D.r) D.b D.x₁ (D.f * D.a * D.logB ^ 4))

theorem Inputs.matched {D : @Data P fields} {W : System s t} {f : Adic.Family t}
    (h : Inputs D W f) (hl : 45 ≤ D.logB) :
    Covolume.Matched (f.system W) D.b D.x₁ (D.m * D.totalRemainder)
      (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3) := by
  cases h with
  | intro action d full primes vectors estimates heights =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := heights.estimates hm.ne' (exp_pos _).le (Adic.Ratios.budget D hl)
    have short := Estimates.spanning (d := d) (a := vectors) D hl action.injective primes estimates
      (allowance D hl)
    exact .intro action short d.data full.le (bounds.bounds d)

end Inequality.Short

namespace Projection
open Inequality New

def ChainEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), Short.Inputs D W f

theorem matchedOfChain (fields : Construction.Fields) (h : ChainEstimates fields) :
    MatchedEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := h D hl
  exact ⟨s, t, f.system W, data.matched hl⟩

end Projection

theorem Criterion.fromChain
    (inputs : ∃ cutoff, Projection.ChainEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromMatchedDimension
    ⟨cutoff, Projection.matchedOfChain (Quadratic.fields cutoff) estimates⟩
