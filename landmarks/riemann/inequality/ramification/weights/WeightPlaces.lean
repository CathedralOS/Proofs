/-
The labels and the chosen CM type follow grh-lean
72fead102f663d5c7a407964a13dc0cf9d977207, grh/src/New/Reduction/Data/FieldsAndPlaces.lean,
Apache-2.0 (see LICENSE). Here labels already are residue classes. We prove
surjectivity onto the infinite places by comparing finite cardinalities.
-/
import SourceWeights

noncomputable section
namespace Inequality.Ramification.Weights
open New NumberField Quadratic Quadratic.Level IsCyclotomicExtension
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))

/-- The base embedding is the inclusion ℚ(i√d) ⊂ ℂ. -/
def fixedLift : E D →ₐ[QuadField P.d] ℂ := IsAlgClosed.lift

def automorphism : Label D ≃* (E D ≃ₐ[QuadField P.d] E D) :=
  (autEquivPow (E D) (Level.irreducible _ _ (Level.coprime P
    (@Data.towerExp P (Quadratic.fields cutoff) D)))).symm

def complexAt (τ : Label D) : E D →+* ℂ :=
  ((fixedLift D).comp (automorphism D τ).toAlgHom).toRingHom

theorem complexAt_base (τ : Label D) (x : QuadField P.d) :
    complexAt D τ (algebraMap (QuadField P.d) (E D) x) = x.val :=
  ((fixedLift D).comp (automorphism D τ).toAlgHom).commutes x

abbrev modulus := P.q₁ (@Data.towerExp P (Quadratic.fields cutoff) D)

theorem complexAt_zeta (τ : Label D) :
    complexAt D τ (zeta (modulus D) (QuadField P.d) (E D)) =
      fixedLift D (zeta (modulus D) (QuadField P.d) (E D)) ^ (τ : ZMod (modulus D)).val := by
  change fixedLift D (automorphism D τ _) = _
  unfold automorphism
  rw [autEquivPow_symm_apply_zeta, map_pow]

theorem distinct_places : Function.Injective
    (fun τ : Label D => InfinitePlace.mk (complexAt D τ)) := by
  intro τ υ h
  rcases InfinitePlace.mk_eq_iff.mp h with eq | conj
  · apply (automorphism D).injective
    exact AlgEquiv.ext fun x => (fixedLift D).injective (RingHom.congr_fun eq x)
  · have real : ComplexEmbedding.IsReal (algebraMap (QuadField P.d) ℂ) := by
      apply RingHom.ext
      intro x
      have e := RingHom.congr_fun conj (algebraMap (QuadField P.d) (E D) x)
      change Star.star (complexAt D τ (algebraMap (QuadField P.d) (E D) x)) =
        complexAt D υ (algebraMap (QuadField P.d) (E D) x) at e
      rw [complexAt_base, complexAt_base] at e
      exact e
    exact (IsTotallyComplex.complexEmbedding_not_isReal _ real).elim

theorem card_places : Fintype.card (Label D) = Fintype.card (InfinitePlace (E D)) := by
  have dim : Module.finrank ℚ (E D) = 2 * Fintype.card (InfinitePlace (E D)) := by
    simp [← InfinitePlace.sum_mult_eq, mul_comm]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) ((Level.degree D).symm.trans dim)

def placeEquiv : Label D ≃ InfinitePlace (E D) :=
  Equiv.ofBijective (fun τ => InfinitePlace.mk (complexAt D τ))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨distinct_places D, card_places D⟩)

theorem mk_complexAt (τ : Label D) : InfinitePlace.mk (complexAt D τ) = placeEquiv D τ := rfl

end Inequality.Ramification.Weights
