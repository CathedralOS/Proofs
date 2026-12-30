import ClearedSubgroup
import IntegralGenerators
import GaugeSource

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
open Frames Divisibility.Colength LinearMap
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]

/-- For a linear probe, integral basis multiples require no extra tests. -/
theorem clear_iff (r : Divisibility.Rates) (F : SourceForms D hl →ₗ[ℂ] ℂ) :
    (∀ x ∈ gaugeForms D hl, Cleared r (F x)) ↔
      (∀ p, Cleared r (F (generator D hl (chosen D hl) p))) ∧
        ∀ z, Cleared r (F (correction D hl z).val) := by
  constructor
  · exact fun h => ⟨fun p => h _ (gauge_generator D hl (chosen D hl) p),
      fun z => h _ (correction D hl z).property⟩
  · rintro ⟨columns, extra⟩
    let H := (clearedValues r).comap F.toAddMonoidHom
    have le : gaugeForms D hl ≤ H := by
      apply (inclusion_iff D hl H).mpr
      refine ⟨fun p i => ?_, extra⟩
      let a := RingOfIntegers.basis (E D) i
      have integral : IsIntegral ℤ (liftInteger D a) :=
        a.property.map (fixedLift D).toRingHom.toIntAlgHom
      change Cleared r (F (liftInteger D a • generator D hl (chosen D hl) p))
      rw [map_smul, smul_eq_mul]
      exact (columns p).scale integral
    exact fun _ hx => le hx

private theorem clear_gauge (r : Divisibility.Rates) (F : NormSpace D hl →ₗ[ℂ] ℂ)
    (columns : ∀ p, Cleared r (F ((toForms D hl).symm (generator D hl (chosen D hl) p))))
    (extra : ∀ z, Cleared r (F ((toForms D hl).symm (correction D hl z).val)))
    (x : NormSpace D hl) (hx : x ∈ gauge D hl) : Cleared r (F x) := by
  have row : Cleared r (F ((toForms D hl).symm ((toForms D hl) x))) :=
    (clear_iff D hl r (F ∘ₗ (toForms D hl).symm.toLinearMap)).mpr
      ⟨columns, extra⟩ _ hx
  rwa [LinearEquiv.symm_apply_apply] at row

variable {s t : ℕ} (W : System s t) (f : Adic.Family t) (r : Divisibility.Rates)
    (ι : Vec s →ₗ[ℂ] NormSpace D hl)
    (ρ : W.G → NormSpace D hl →ₗ[ℂ] Vec t)
    [Module.Finite ℤ ((gauge D hl).comap ι.toAddMonoidHom)]
    [Module.Free ℤ ((gauge D hl).comap ι.toAddMonoidHom)]

/-- Pull the simultaneous tests through a restriction of the source.
    Only the full-space evaluation uses the explicit residue corrections. -/
def awayOfFrames (tests : f.Twist → Set (Vec t →ₗ[ℂ] ℂ))
    (detect : ∀ v, Adic.prime v ∉ r.support → ∀ ξ, (Adic.prime v).Coprime (f.level ξ) →
      ∀ y, (∀ φ ∈ tests ξ, Adic.value v (φ y) ≤ 1) → y ∈ f.atTwist v ξ)
    (columns : ∀ g ξ, ∀ φ ∈ tests ξ, ∀ p, Cleared r
      (φ (ρ g ((toForms D hl).symm (generator D hl (chosen D hl) p)))))
    (extra : ∀ g ξ, ∀ φ ∈ tests ξ, ∀ z, Cleared r
      (φ (ρ g ((toForms D hl).symm (correction D hl z).val)))) :
    Away ((gauge D hl).comap ι.toAddMonoidHom) W f r (fun g => ρ g ∘ₗ ι) where
  tests := tests
  detect := detect
  clear i g ξ φ hφ :=
    clear_gauge D hl r (φ ∘ₗ ρ g) (columns g ξ φ hφ) (extra g ξ φ hφ)
      (ι (Divisibility.Colength.columns ((gauge D hl).comap ι.toAddMonoidHom) i))
      (Module.finBasis ℤ ((gauge D hl).comap ι.toAddMonoidHom) i).property

end Inequality.Ramification.Localize
end
