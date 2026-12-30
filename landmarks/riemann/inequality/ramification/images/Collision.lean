import ClearedImage
import LatticeMinimum

noncomputable section
namespace Inequality.Ramification.Images
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

abbrev Column := Fin (width D) → O D

def vector (x : Column D) : Minimum.Vector D := fun i => (x i).val

variable {X : Ambient D} {r : ℕ}

def color (h : Clears (r : O D) (X⁻¹).val) (x : Column D) :=
  reduced D h *ᵥ (reduce (E D) ((r ^ 2 : ℕ) : O D) ∘ (integer (E D) ∘ x))

theorem color_range (h : Clears (r : O D) (X⁻¹).val) (x : Column D) :
    color D h x ∈ Set.range (reduced D h).mulVec := ⟨_, rfl⟩

theorem lift_entry (h : Clears (r : O D) (X⁻¹).val) (x : Column D) (i : Fin (width D)) :
    ((lift D h *ᵥ (integer (E D) ∘ x)) i).val =
      (r : A D) * ((X⁻¹).val *ᵥ (embed D ∘ vector D x)) i := by
  have eq := (integers (E D)).subtype.map_mulVec (lift D h) (integer (E D) ∘ x) i
  rw [lift_val, smul_mulVec] at eq
  exact eq

/-- A collision modulo r² lets us divide the difference of the two
    columns by r and stay in the lattice moved by X. -/
theorem collision (hr : r ≠ 0) (h : Clears (r : O D) (X⁻¹).val) {x y : Column D}
    (eq : color D h x = color D h y) :
    Inside D X ((r : E D)⁻¹ • (vector D x - vector D y)) := by
  have scalars : embed D ∘ ((r : E D)⁻¹ • (vector D x - vector D y)) =
      embed D (r : E D)⁻¹ • ((embed D ∘ vector D x) - (embed D ∘ vector D y)) := by
    funext i
    simp
  have cancel : embed D (r : E D)⁻¹ * (r : A D) = 1 := by
    rw [← map_natCast (embed D), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hr), map_one]
  intro i
  obtain ⟨q, hq, heq⟩ := (reduce_zero_iff (E D) ((r ^ 2 : ℕ) : O D)
    ((lift D h *ᵥ (integer (E D) ∘ x)) i - (lift D h *ᵥ (integer (E D) ∘ y)) i)).mp
      (by rw [map_sub, RingHom.map_mulVec, RingHom.map_mulVec]
          exact sub_eq_zero.mpr (congrFun eq i))
  change embed D ((r ^ 2 : ℕ) : E D) * q =
    ((lift D h *ᵥ (integer (E D) ∘ x)) i).val - ((lift D h *ᵥ (integer (E D) ∘ y)) i).val at heq
  rw [map_natCast, Nat.cast_pow, sq, mul_assoc,
    lift_entry, lift_entry, ← mul_sub] at heq
  have reg : IsUnit (r : A D) := by
    rw [← map_natCast (embed D)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hr)).map (embed D)
  rw [scalars, mulVec_smul, mulVec_sub, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
    ← reg.mul_left_cancel heq, ← mul_assoc, cancel, one_mul]
  exact hq

end Inequality.Ramification.Images
end
