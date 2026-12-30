import FiniteClassSet

namespace Inequality.Ramification
open New Module Quadratic.Level Quadratic.Level.Finite Residues Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}

/-- The class set is finite for the constructed group. Supply a unitary
    coefficient representation and the estimates on the resulting space. -/
inductive FormInputs (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro {d : ℕ} [NeZero d] (ρ : Representation ℂ (standardLevel D hl).rational (Vec d))
      (unitary : (standardLevel D hl).PreservesMass ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := standardLevel D hl
        let r := (Grid.uniform D hl).choose
        let _ := Grid.finite D hl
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

theorem FormInputs.frames {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D} (h : FormInputs D hl) :
    FrameInputs D hl := by
  cases h with
  | intro ρ unitary build =>
    exact .intro (Grid.short_bases D hl).choose_spec ρ unitary build

end Inequality.Ramification

namespace Projection
open New Inequality

def FormEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.FormInputs D hl

theorem framesOfForms (cutoff : Parameters → ℝ) (h : FormEstimates cutoff) :
    FrameEstimates cutoff := by
  intro P D hl
  exact (h D hl).frames

theorem formCost (cutoff : Parameters → ℝ) (h : FormEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  frameCost cutoff (framesOfForms cutoff h)

end Projection

theorem Criterion.fromForms (inputs : ∃ cutoff, Projection.FormEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromFrames ⟨cutoff, Projection.framesOfForms cutoff estimates⟩
