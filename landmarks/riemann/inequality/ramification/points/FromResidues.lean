import Residues

namespace Inequality.Ramification
open New Residues

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

inductive ResidueInputs (D : @Data P fields) (W : System s t) (f : Adic.Family t)
    (hl : 45 ≤ D.logB) : Prop where
  | intro [Group (f.system W).G] [Fintype (f.system W).G] {S T I E X : Type}
      [Fintype I] [Nonempty I] [NormedAddCommGroup E]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
      (card : ∀ i, Nat.card (K i) = D.N)
      [Fintype X] [MulAction (UnitsAt K) X]
      (a : Scalars (UnitsAt K) X S) (cut : Vec s →ₗ[ℂ] S)
      (equations : Equations K a.translate cut)
      (m : Model D W f S T I E cut (a.restrict D cut (generators K card)
        (count K card).le (orders K card) (equations.cycles K card a.translate cut)))
      (estimates : Short.Estimates (m.source hl) m.vectors (D.m * D.totalRemainder) D.x)
      (system : Adic.Hecke.SystemData D W f)

theorem ResidueInputs.points {D : @Data P fields} {W : System s t} {f : Adic.Family t}
    {hl : 45 ≤ D.logB} (h : ResidueInputs D W f hl) : PointInputs D W f hl := by
  cases h with
  | intro K card a cut equations m estimates system =>
    exact .intro a cut (generators K card) (count K card).le (orders K card)
      (equations.cycles K card a.translate cut) m estimates system

end Inequality.Ramification

namespace Projection
open New Inequality

def ResidueEstimates (fields : Construction.Fields) : Prop :=
  ∀ {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB),
    ∃ (s t : ℕ) (W : System s t) (f : Adic.Family t), Ramification.ResidueInputs D W f hl

theorem pointsOfResidues (fields : Construction.Fields) (h : ResidueEstimates fields) :
    PointEstimates fields := by
  intro P D hl
  obtain ⟨s, t, W, f, data⟩ := h D hl
  exact ⟨s, t, W, f, data.points⟩

theorem residueCost (fields : Construction.Fields) (h : ResidueEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  pointCost fields (pointsOfResidues fields h) D hl

end Projection

theorem Criterion.fromResidues
    (inputs : ∃ cutoff, Projection.ResidueEstimates (Quadratic.fields cutoff)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  let fields := Quadratic.fields cutoff
  exact Criterion.fromPoints
    ⟨cutoff, Projection.pointsOfResidues fields estimates⟩
