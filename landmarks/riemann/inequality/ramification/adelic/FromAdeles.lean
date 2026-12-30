import AdelicScaling
import FromPrincipal

namespace Inequality.Ramification
open New Module Quadratic.Level Residues
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}

inductive AdelicInputs (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) : Prop where
  | intro {H S : Type} [Group H] [NormedAddCommGroup S]
      [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {n : ℕ} [NeZero n]
      (G : FiniteGroup D H) (inside : G.Contains)
      (ρ : Representation ℂ G.rational (Vec n)) (e : S ≃ₗ[ℂ] (G.principalData.levels hl).forms ρ)
      (build :
        letI := Quadratic.fields cutoff
        let L := G.principalData.levels hl
        let R := (G.scaling inside hl).reduction hl
        let K := residue D
        let _ := R.action
        let _ := finitePoints (L := L) ρ e
        let _ := Fintype.ofFinite L.Points
        let a := R.coordinates ρ e
        Function.Injective (restriction K a.translate) →
          Estimates D hl K (Quadratic.Level.card D) a (restriction K a.translate)
            (equations K a.translate))

theorem AdelicInputs.principal {D : @Data P (Quadratic.fields cutoff)} {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    (h : AdelicInputs D hl) :
    letI := Quadratic.fields cutoff
    PrincipalInputs D hl := by
  cases h with
  | intro G inside ρ e build => exact .intro G.principalData (G.scaling inside hl) ρ e build

end Inequality.Ramification

namespace Projection
open New Inequality

def AdelicEstimates (cutoff : Parameters → ℝ) : Prop :=
  letI := Quadratic.fields cutoff
  ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ D.logB),
    Ramification.AdelicInputs D hl

theorem principalOfAdeles (cutoff : Parameters → ℝ) (h : AdelicEstimates cutoff) :
    PrincipalEstimates cutoff := by
  intro P D hl
  exact (h D hl).principal

theorem adelicCost (cutoff : Parameters → ℝ) (h : AdelicEstimates cutoff) :
    letI := Quadratic.fields cutoff
    ∀ {P : Parameters} (D : @Data P (Quadratic.fields cutoff)), 45 ≤ D.logB →
      D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  principalCost cutoff (principalOfAdeles cutoff h)

end Projection

theorem Criterion.fromAdeles (inputs : ∃ cutoff, Projection.AdelicEstimates cutoff) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine := by
  obtain ⟨cutoff, estimates⟩ := inputs
  exact Criterion.fromPrincipal ⟨cutoff, Projection.principalOfAdeles cutoff estimates⟩
