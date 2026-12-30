import BoundCertificate
import FromPresentation
import FrameClearance
import DividedColumns

noncomputable section
namespace Inequality.Ramification.Arithmetic
open LinearMap Module Real
open New Quadratic.Level Quadratic.Level.Finite Definite Denominators Residues Contrast
open scoped Classical
open _root_.Inequality.Ramification.Symmetric Frames Localize Divisibility.Colength Divisibility.Minors
attribute [local instance] Quadratic.Level.residueClass adelicStar reductionAction

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]

def onSource {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T] {t : ℕ}
    (d : Presentation (D := D) (residue D) (chart D hl) G T I t) (g : G) :
    NormSpace D hl →ₗ[ℂ] Vec t :=
  d.basis.toLinearMap ∘ₗ (Isometry.both d.factors).rangeRestrict ∘ₗ d.ρ g ∘ₗ d.B

abbrev sourceLattice := pull (residue D) (chart D hl) (gauge D hl)

inductive Tested (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)] : Prop where
  | intro {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      {t : ℕ} (f : Adic.Family t) (d : Presentation (D := D) (residue D) (chart D hl) G T I t)
      (tests : f.Twist → Set (Vec t →ₗ[ℂ] ℂ))
      (detect : ∀ v, Adic.prime v ∉ d.rates.support → ∀ ξ, (Adic.prime v).Coprime (f.level ξ) →
        ∀ y, (∀ φ ∈ tests ξ, Adic.value v (φ y) ≤ 1) → y ∈ f.atTwist v ξ)
      (divided : ∀ g ξ, ∀ φ ∈ tests ξ, ∀ p, Cleared d.rates
        (φ (onSource D hl d g ((toForms D hl).symm (generator D hl (chosen D hl) p))) /
          liftInteger D (divisor D hl p.1)))
      (inside : ∀ v, Adic.prime v ∈ d.rates.support →
        LocalTests v (sourceLattice D hl) (target _ _ (gauge D hl) f d) f d.rates
          (finrank ℂ (NormSpace D hl)) (raw _ _ d))
      (check : letI := Quadratic.fields cutoff
        ∀ g σ p, Fintype.card (Contrast.Index (residue D) (chart D hl)) *
          (target _ _ (gauge D hl) f d).size (raw _ _ d g (Contrast.basis _ _ p)) σ ≤
        exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))
      (system : Adic.Hecke.SystemData D (target _ _ (gauge D hl) f d) f)

theorem present [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)]
    (h : Tested D hl) : Presented (residue D) (chart D hl) (gauge D hl) := by
  cases h with
  | @intro G T I _ _ _ _ _ _ _ _ f d tests detect divided inside check system =>
    let W := target _ _ (gauge D hl) f d
    let ι := restriction (residue D) (chart D hl).translate
    let ρ := onSource D hl d
    have cleared (g : W.G) (ξ) (φ) (hp : φ ∈ tests ξ) :=
      (clear_iff D hl d.rates (φ ∘ₗ ρ g ∘ₗ (toForms D hl).symm.toLinearMap)).mp
        (divided_columns D hl _ _ (divided g ξ φ hp))
    let _ : Module.Finite ℤ ((gauge D hl).comap ι.toAddMonoidHom) :=
      inferInstanceAs (Module.Finite ℤ (sourceLattice D hl))
    let _ : Module.Free ℤ ((gauge D hl).comap ι.toAddMonoidHom) :=
      inferInstanceAs (Module.Free ℤ (sourceLattice D hl))
    let outside := awayOfFrames D hl W f d.rates ι ρ tests detect
      (fun g ξ φ hp => (cleared g ξ φ hp).1) (fun g ξ φ hp => (cleared g ξ φ hp).2)
    let _ : Finite W.G := inferInstanceAs (Finite G)
    exact .intro f d (certificates outside (fun v hv => (inside v hv).certificate)) check system

end Inequality.Ramification.Arithmetic
end
