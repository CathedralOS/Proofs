import ScalarLevel

namespace Inequality.Ramification
open New Module Quadratic.Level Residues
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}

inductive PrincipalInputs (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro {H S : Type} [Group H] [NormedAddCommGroup S]
      [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {n : ℕ} [NeZero n]
      (p : Principal D H) (s : Scaling p)
      (ρ : Representation ℂ p.rational (Vec n)) (e : S ≃ₗ[ℂ] (p.levels hl).forms ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := p.levels hl
        let R := s.reduction hl
        let K := residue D
        let _ := R.action
        let _ := finitePoints (L := L) ρ e
        let _ := Fintype.ofFinite L.Points
        let a := R.coordinates ρ e
        Function.Injective (restriction K a.translate) →
          Estimates D hl K (Quadratic.Level.card D) a (restriction K a.translate)
            (equations K a.translate))

theorem PrincipalInputs.atFields {D : @Data P (Quadratic.fields cutoff)} {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    (h : PrincipalInputs D hl) :
    letI := Quadratic.fields cutoff
    AtFields D hl (residue D) (Quadratic.Level.card D) := by
  cases h with
  | intro p s ρ e build => exact .intro (p.levels hl) (s.reduction hl) ρ e build

end Inequality.Ramification

namespace Projection
open New Inequality

def PrincipalEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.PrincipalInputs D hl

theorem levelOfPrincipal (cutoff : Parameters → ℝ) (h : PrincipalEstimates cutoff) :
    LevelEstimates cutoff := by
  intro P D hl
  exact (h D hl).atFields

theorem principalCost (cutoff : Parameters → ℝ) (h : PrincipalEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  levelCost cutoff (levelOfPrincipal cutoff h)

end Projection

theorem Criterion.fromPrincipal (inputs : ∃ cutoff, Projection.PrincipalEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromLevelClasses ⟨cutoff, Projection.levelOfPrincipal cutoff estimates⟩
