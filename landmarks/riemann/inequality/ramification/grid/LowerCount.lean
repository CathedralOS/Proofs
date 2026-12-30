import Collision
import IntegralGrid

noncomputable section
namespace Inequality.Ramification.Grid
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum Images
open Module
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

variable {X : Ambient D} {r n : ℕ} {c : ℝ}

def column (x : Points (E D) (width D) n) : Column D := entry (E D) ∘ x

theorem close (hr : 0 < r) (h : Clears (r : O D) (X⁻¹).val)
    (bound : ∀ (u : Coord (E D) → Fin (r * n)) (σ : E D →+* ℂ),
      ‖σ (entry (E D) u).val‖ ≤ c * ↑(r * n))
    {x y : Points (E D) (width D) (r * n)}
    (same : color D h (column D x) = color D h (column D y)) :
    (r : E D)⁻¹ • (vector D (column D x) - vector D (column D y)) ∈ box D X (2 * c * n) := by
  refine ⟨collision D hr.ne' h same, ?_⟩
  intro σ i
  rw [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, map_mul, map_inv₀, map_natCast, norm_mul,
    norm_inv, Complex.norm_natCast, map_sub]
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (bound (x i) σ) (bound (y i) σ))) (by positivity : 0 ≤ (r : ℝ)⁻¹)).trans_eq ?_
  have pos : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  push_cast
  field_simp
  ring

/-- Partition the integral grid by color. Subtraction of a chosen point
    in each occupied fiber encodes that fiber in the same short box. -/
theorem lower (hr : 0 < r) (h : Clears (r : O D) (X⁻¹).val)
    (bound : ∀ (u : Coord (E D) → Fin (r * n)) (σ : E D →+* ℂ),
      ‖σ (entry (E D) u).val‖ ≤ c * ↑(r * n)) :
    n ^ (finrank ℚ (E D) * width D) ≤ Nat.card (box D X (2 * c * n)) := by
  let I := Points (E D) (width D) (r * n)
  let f := fun x : I => color D h (column D x)
  let label : I → Set.range f := Set.rangeFactorization f
  let anchor (y : Set.range f) := y.property.choose
  have equal (x : I) : f x = f (anchor (label x)) := (label x).property.choose_spec.symm
  let pack : I → Set.range f × box D X (2 * c * n) :=
    fun x => ⟨label x, ⟨_, close D hr h bound (x := x) (y := anchor (label x)) (equal x)⟩⟩
  have inj : Function.Injective pack := by
    intro x y eq
    have key : label x = label y := congrArg Prod.fst eq
    have diff : (r : E D)⁻¹ • (vector D (column D x) - vector D (column D (anchor (label x)))) =
        (r : E D)⁻¹ • (vector D (column D y) - vector D (column D (anchor (label y)))) :=
      congrArg (fun z => z.2.val) eq
    rw [key] at diff
    have cols := sub_left_inj.mp (smul_right_injective _ (inv_ne_zero
      (Nat.cast_ne_zero.mpr hr.ne' : (r : E D) ≠ 0)) diff)
    funext i
    exact injective (E D) (RingOfIntegers.ext (congrFun cols i))
  obtain ⟨_, _, fin⟩ := uniform_count D (2 * c * n)
  have : Finite (box D X (2 * c * n)) := (fin X).1
  have hn : ((r ^ 2 : ℕ) : O D) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero _ hr.ne')
  have := finite_quotient (E D) hn
  have small : Nat.card (Set.range f) ≤ r ^ (finrank ℚ (E D) * width D) := by
    have le : Set.range f ⊆ Set.range (reduced D h).mulVec := by
      rintro _ ⟨x, rfl⟩
      exact color_range D h (column D x)
    have lim := small_image D hr.ne' h
    rw [RingOfIntegers.rank] at lim
    exact (Nat.card_le_card_of_injective _ (Set.inclusion_injective le)).trans lim
  have total := Nat.card_le_card_of_injective _ inj
  unfold I at total
  rw [size, Nat.card_prod, mul_pow] at total
  exact Nat.le_of_mul_le_mul_left (total.trans (Nat.mul_le_mul_right _ small)) (pow_pos hr _)

end Inequality.Ramification.Grid
end
