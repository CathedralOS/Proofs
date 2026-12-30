import ShortFrames
import FromBounded

namespace Inequality.Ramification
open New Module Quadratic.Level Quadratic.Level.Finite Residues Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}

/-- Short independent columns supply one uniform denominator.
    The estimate builder can use the resulting explicit bound. -/
inductive FrameInputs (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro {B : ℝ} (short : Frames.ShortBases D B)
      {d : ℕ} [NeZero d] (ρ : Representation ℂ (standardLevel D hl).rational (Vec d))
      (unitary : (standardLevel D hl).PreservesMass ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := standardLevel D hl
        let r := (Frames.bounded D short).choose
        let _ := finite_points D hl (Frames.bounded D short)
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

theorem FrameInputs.bounded {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D} (h : FrameInputs D hl) :
    BoundedInputs D hl := by
  cases h with
  | intro short ρ unitary build =>
    have uniform := (Frames.bounded D short).choose_spec
    exact .intro uniform.1 uniform.2 ρ unitary build

end Inequality.Ramification

namespace Projection
open New Inequality

def FrameEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.FrameInputs D hl

theorem boundedOfFrames (cutoff : Parameters → ℝ) (h : FrameEstimates cutoff) :
    BoundedEstimates cutoff := by
  intro P D hl
  exact (h D hl).bounded

theorem frameCost (cutoff : Parameters → ℝ) (h : FrameEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  boundedCost cutoff (boundedOfFrames cutoff h)

end Projection

theorem Criterion.fromFrames (inputs : ∃ cutoff, Projection.FrameEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromBounded ⟨cutoff, Projection.boundedOfFrames cutoff estimates⟩
