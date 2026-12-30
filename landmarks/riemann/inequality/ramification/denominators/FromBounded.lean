import ClassCount

namespace Inequality.Ramification
open New Module Quadratic.Level Quadratic.Level.Finite Residues Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}

/-- Replace finiteness by a uniform denominator on rational left cosets.
    The estimate builder can use the resulting explicit bound. -/
inductive BoundedInputs (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro {r : ℕ} (hr : 0 < r) (uniform : Uniform D r)
      {d : ℕ} [NeZero d] (ρ : Representation ℂ (standardLevel D hl).rational (Vec d))
      (unitary : (standardLevel D hl).PreservesMass ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := standardLevel D hl
        let _ := finite_points D hl ⟨r, hr, uniform⟩
        let R := ((standard D).scaling (supported D) hl).reduction hl
        let K := residue D
        let _ := R.action
        let _ := Fintype.ofFinite L.Points
        let a := R.coordinates ρ (L.realization ρ)
        Nat.card L.Points ≤ capacity D (r : O D) →
        (∀ u v, ‖a.translate u v‖ = ‖v‖) →
        Function.Injective (restriction K a.translate) →
          Estimates D hl K (Quadratic.Level.card D) a (restriction K a.translate)
            (equations K a.translate))

theorem BoundedInputs.unitary {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D} (h : BoundedInputs D hl) :
    UnitaryInputs D hl := by
  cases h with
  | intro hr uniform ρ unitary build =>
    let _ := finite_points D hl ⟨_, hr, uniform⟩
    exact .intro ρ unitary (build (Denominators.count D hl hr uniform))

end Inequality.Ramification

namespace Projection
open New Inequality

def BoundedEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.BoundedInputs D hl

theorem unitaryOfBounded (cutoff : Parameters → ℝ) (h : BoundedEstimates cutoff) :
    UnitaryEstimates cutoff := by
  intro P D hl
  exact (h D hl).unitary

theorem boundedCost (cutoff : Parameters → ℝ) (h : BoundedEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  unitaryCost cutoff (unitaryOfBounded cutoff h)

end Projection

theorem Criterion.fromBounded (inputs : ∃ cutoff, Projection.BoundedEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromUnitary ⟨cutoff, Projection.unitaryOfBounded cutoff estimates⟩
