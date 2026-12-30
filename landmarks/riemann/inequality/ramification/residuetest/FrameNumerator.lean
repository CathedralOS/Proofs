import FiniteGauge
import GaugeRank

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Frames

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open scoped Classical

abbrev chosen := Pairing.improved_frames D hl
abbrev divisor (c : Point D hl) := denominator D (testAt D hl c).r

theorem divisor_ne (c : Point D hl) : divisor D hl c ≠ 0 :=
  denominator_ne D (testAt D hl c).positive

theorem lift_injective : Function.Injective (liftInteger D) :=
  fun _ _ e => RingOfIntegers.ext ((fixedLift D).injective e)

theorem read_iff (f : SourceForms D hl) (c : Point D hl) (u : Raw D) :
    f.val c.out = normalized D (fixedLift D ∘ basisAction D (testAt D hl c).Y u) ↔
      ∀ i, read D hl (chosen D hl) f (c, i) = fixedLift D (u i) := by
  let Y := frame D hl (chosen D hl) c
  let e := (move D Y).trans (normalized D)
  have eq : fixedLift D ∘ basisAction D Y u = action D Y.val *ᵥ (fixedLift D ∘ u) :=
    funext ((fixedLift D).toRingHom.map_mulVec (arithmeticSchur D Y.val) u)
  change f.val c.out = normalized D (fixedLift D ∘ basisAction D Y u) ↔ _
  rw [eq]
  change f.val c.out = e (fixedLift D ∘ u) ↔ ∀ i, e.symm (f.val c.out) i = _
  rw [← LinearEquiv.symm_apply_eq]
  exact funext_iff

/-- In frame coordinates, the numerator is the given value multiplied
    by the prescribed denominator. No existential choice is ambiguous. -/
theorem test_read (f : SourceForms D hl) :
    GaugeIntegral D hl f ↔ ∀ c : Point D hl, ∃ a : Values D,
      residueVector D (divisor D hl c) a ∈ kernel D (testAt D hl c).r (testAt D hl c).inside ∧
      ∀ i, liftInteger D (divisor D hl c) * read D hl (chosen D hl) f (c, i) =
        liftInteger D (a i) := by
  rw [gauge_iff]
  apply forall_congr'
  intro c
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  rw [read_iff]
  apply forall_congr'
  intro i
  let t := divisor D hl c
  have nz : fixedLift D t.val ≠ 0 :=
    (map_ne_zero (fixedLift D)).mpr (fun h => divisor_ne D hl c (RingOfIntegers.ext h))
  change _ = fixedLift D (t.val⁻¹ * (a i).val) ↔ fixedLift D t.val * _ = fixedLift D (a i).val
  rw [map_mul, map_inv₀, eq_inv_mul_iff_mul_eq₀ nz]

def numerator (f : gaugeForms D hl) (c : Point D hl) : Values D :=
  ((test_read D hl f.val).mp f.property c).choose

theorem numerator_ok (f : gaugeForms D hl) (c : Point D hl) :
    residueVector D (divisor D hl c) (numerator D hl f c) ∈
      kernel D (testAt D hl c).r (testAt D hl c).inside :=
  ((test_read D hl f.val).mp f.property c).choose_spec.1

theorem numerator_value (f : gaugeForms D hl) (c : Point D hl) (i : BasisIndex D) :
    liftInteger D (numerator D hl f c i) =
      liftInteger D (divisor D hl c) * read D hl (chosen D hl) f.val (c, i) :=
  (((test_read D hl f.val).mp f.property c).choose_spec.2 i).symm

theorem numerator_add (f g : gaugeForms D hl) (c : Point D hl) (i : BasisIndex D) :
    numerator D hl (f + g) c i = numerator D hl f c i + numerator D hl g c i := by
  apply lift_injective D
  rw [numerator_value, map_add (liftInteger D), numerator_value, numerator_value]
  change _ * read D hl (chosen D hl) (f.val + g.val) (c, i) = _
  rw [map_add, Pi.add_apply, mul_add]

end Inequality.Ramification.Localize
end
