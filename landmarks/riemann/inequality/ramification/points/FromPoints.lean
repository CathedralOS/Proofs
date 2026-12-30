import Scalars
import FromOrbits
import Adaptive

namespace Inequality.Ramification
open New LinearMap

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

inductive PointInputs (D : @Data P fields) (W : System s t) (f : Adic.Family t)
    (hl : 45 ≤ D.logB) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I E G X : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      [CommGroup G] [Fintype X] [MulAction G X]
      (a : Scalars G X S) (cut : Vec s →ₗ[ℂ] S) (generators : List G)
      (count : generators.length ≤ D.f)
      (orders : ∀ g ∈ generators, orderOf g = D.N - 1)
      (equations : ∀ v, v ∈ range cut ↔
        ∀ g ∈ generators, cycleSum (D.N - 1) (a.translate g) v = 0)
      (m : Model D W f S T I E cut (a.restrict D cut generators count orders equations))
      (estimates : Short.Estimates (m.source hl) m.vectors (D.m * D.totalRemainder) D.x)
      (system : Adic.Hecke.SystemData D W f)

theorem PointInputs.orbits {D : @Data P fields} {W : System s t} {f : Adic.Family t}
    {hl : 45 ≤ D.logB} (h : PointInputs D W f hl) : Inputs D W f hl := by
  cases h with
  | intro _ _ _ _ _ _ m estimates system => exact .intro m estimates system

end Inequality.Ramification

namespace Projection
open New Inequality

def PointEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB),
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), Ramification.PointInputs D W f hl

theorem orbitsOfPoints (fields : Construction.Fields) (h : PointEstimates fields) :
    OrbitEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := h D hl
  exact ⟨s, t, W, f, data.orbits⟩

theorem pointCost (fields : Construction.Fields) (h : PointEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  adaptive fields (heckeOfOrbits fields (orbitsOfPoints fields h)) D hl

end Projection

theorem Criterion.fromPoints
    (inputs : ∃ cutoff, Projection.PointEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let fields := Quadratic.fields cutoff
  exact Criterion.fromAdaptive
    ⟨cutoff, Projection.heckeOfOrbits fields (Projection.orbitsOfPoints fields estimates)⟩
