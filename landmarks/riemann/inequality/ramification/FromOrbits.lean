import RealizeCut

namespace Inequality.Ramification
open New Module

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

inductive Inputs (D : @Data P fields) (W : System s t) (f : Adic.Family t)
    (hl : 45 ≤ D.logB) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I E : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      {cut : Vec s →ₗ[ℂ] S} {restriction : Cut D cut}
      (m : Model D W f S T I E cut restriction)
      (estimates : Short.Estimates (m.source hl) m.vectors (D.m * D.totalRemainder) D.x)
      (system : Adic.Hecke.SystemData D W f)

theorem Inputs.hecke {D : @Data P fields} {W : System s t} {f : Adic.Family t}
    {hl : 45 ≤ D.logB} (h : Inputs D W f hl) : Adic.Hecke.Inputs D W f := by
  cases h with
  | intro m estimates system =>
    exact .intro (m.action hl) (m.source hl) rfl m.primes m.vectors estimates system

end Inequality.Ramification

namespace Projection
open New Inequality

def OrbitEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB),
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), Ramification.Inputs D W f hl

theorem heckeOfOrbits (fields : Construction.Fields) (h : OrbitEstimates fields) :
    HeckeEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := h D hl
  exact ⟨s, t, W, f, data.hecke⟩

theorem orbitCost (fields : Construction.Fields) (h : OrbitEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (200001 / 100000 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  heckeCost fields (heckeOfOrbits fields h) D hl

end Projection

theorem Criterion.fromOrbits
    (inputs : ∃ cutoff, Projection.OrbitEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromHecke
    ⟨cutoff, Projection.heckeOfOrbits (Quadratic.fields cutoff) estimates⟩
