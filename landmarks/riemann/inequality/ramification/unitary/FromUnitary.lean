import Standard
import ClassTransport
import FromAdeles

namespace Inequality.Ramification
open New Module Quadratic.Level Quadratic.Level.Finite Residues Definite
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}

noncomputable abbrev standardLevel (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :=
  (standard D).principalData.levels hl

/-- For the actual standard unitary group we still need a finite class
    set, a nonzero unitary coefficient representation and the estimates
    on its restricted space. The full Hilbert space and its realization
    by forms are constructed from the class set. -/
inductive UnitaryInputs (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro [Finite (standardLevel D hl).Points] {d : ℕ} [NeZero d]
      (ρ : Representation ℂ (standardLevel D hl).rational (Vec d))
      (unitary : (standardLevel D hl).PreservesMass ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := standardLevel D hl
        let R := ((standard D).scaling (supported D) hl).reduction hl
        let K := residue D
        let _ := R.action
        let _ := Fintype.ofFinite L.Points
        let a := R.coordinates ρ (L.realization ρ)
        (∀ u v, ‖a.translate u v‖ = ‖v‖) →
        Function.Injective (restriction K a.translate) →
          Estimates D hl K (Quadratic.Level.card D) a (restriction K a.translate)
            (equations K a.translate))

theorem UnitaryInputs.adelic {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D} (h : UnitaryInputs D hl) :
    AdelicInputs D hl := by
  cases h with
  | intro ρ unitary build =>
    let L := standardLevel D hl
    let R := ((standard D).scaling (supported D) hl).reduction hl
    let _ := Fintype.ofFinite L.Points
    exact .intro (standard D) (supported D) ρ (L.realization ρ)
      (build (R.norm_preserved ρ unitary))

end Inequality.Ramification

namespace Projection
open New Inequality

def UnitaryEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.UnitaryInputs D hl

theorem adelicOfUnitary (cutoff : Parameters → ℝ) (h : UnitaryEstimates cutoff) :
    AdelicEstimates cutoff := by
  intro P D hl
  exact (h D hl).adelic

theorem unitaryCost (cutoff : Parameters → ℝ) (h : UnitaryEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  adelicCost cutoff (adelicOfUnitary cutoff h)

end Projection

theorem Criterion.fromUnitary (inputs : ∃ cutoff, Projection.UnitaryEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromAdeles ⟨cutoff, Projection.adelicOfUnitary cutoff estimates⟩
