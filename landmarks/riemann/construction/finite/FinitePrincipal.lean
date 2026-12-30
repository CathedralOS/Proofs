import Mathlib.NumberTheory.NumberField.House
import FiniteLattice
import PrincipalSize

noncomputable section
namespace Quadratic.Level.Finite
open New NumberField
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev A := Adeles (E D)
abbrev embed : E D →+* A D := diagonal (E D)
def J : AddSubgroup (A D) := scaled (E D) (principal D)

/-- The level generator comes from the quadratic base. -/
def scale : 𝓞 (E D) :=
  RingOfIntegers.mapRingHom (algebraMap (QuadField P.d) (E D))
    (star (@Data.piMBar P (fields cutoff) D))

theorem scale_val : (scale D).val = principal D := rfl

theorem scale_eq_star : scale D = star (RingOfIntegers.mapRingHom
    (algebraMap (QuadField P.d) (E D)) (@Data.piMBar P (fields cutoff) D)) := by
  obtain ⟨σ, _⟩ := NumberField.exists_conjugate_one_le_norm (one_ne_zero : (1 : 𝓞 (E D)) ≠ 0)
  let a : Integers P := @Data.piMBar P (fields cutoff) D
  let φ := algebraMap (QuadField P.d) (E D)
  apply RingOfIntegers.ext
  apply σ.injective
  exact (IsCMField.complexEmbedding_complexConj _ (σ.comp φ) a.val).trans
    (IsCMField.complexEmbedding_complexConj _ σ (φ a.val)).symm

theorem principal_ne_zero : principal D ≠ 0 := by
  let a : Integers P := @Data.piMBar P (fields cutoff) D
  have hn (i : Fin 2) : (auxiliary D i : Integers P) ≠ 0 :=
    Nat.cast_ne_zero.mpr (@Data.levelPrime_prime P (fields cutoff) D i).ne_zero
  have nonzero : a * star a ≠ 0 := by
    rw [show a * star a = (auxiliary D 0 : Integers P) * auxiliary D 1 from
      @Data.piMBar_mul_star P (fields cutoff) D]
    exact mul_ne_zero (hn 0) (hn 1)
  exact map_ne_zero_iff (algebraMap (QuadField P.d) (E D)) (algebraMap (QuadField P.d) (E D)).injective |>.mpr
    (show (star a).val ≠ 0 from fun h => right_ne_zero_of_mul nonzero (RingOfIntegers.ext h))

theorem integral_iff (a : E D) :
    embed D a ∈ J D ↔ ∃ q : 𝓞 (E D), a = principal D * (q : E D) :=
  diagonal_scaled_iff (E D) (principal_ne_zero D) a

theorem integral : ∀ a, embed D a ∈ J D → ∃ q : 𝓞 (E D), a = principal D * (q : E D) :=
  fun a => (integral_iff D a).mp

end Quadratic.Level.Finite
end
