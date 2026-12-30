import Gram
import UniformDenominator

noncomputable section
namespace Inequality.Ramification.Frames
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]

def Integral (M : Matrix ι ι (Adeles K)) : Prop :=
  ∀ i j, M i j ∈ integers K

theorem clears_mul {X Y : Matrix ι ι (Adeles K)} {r : 𝓞 K}
    (hx : Integral X) (hy : Clears r Y) : Clears r (X * Y) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply (integers K).sum_mem
  intro k _
  rw [mul_left_comm]
  exact (integers K).mul_mem (hx i k) (hy k j)

variable [StarRing K]

theorem integral_square {X : Matrix ι ι (Adeles K)} (hx : Integral X) : Integral (Xᴴ * X) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (integers K).sum_mem fun k _ => (integers K).mul_mem (star_integral K (hx k i)) (hx k j)

variable [DecidableEq ι]

/-- The moved frame X⁻¹Y and the rational frame Y have the same Gram
    matrix. Integrality of the first makes the second Gram global. -/
theorem integral_gram (X : Matrix.unitaryGroup ι (Adeles K)) (Y : BasisMatrix K ι)
    (h : Integral ((X⁻¹).val * Y.val.map (diagonal K))) (i j : ι) :
    ∃ a : 𝓞 K, gram Y i j = a.val := by
  have adj (a : K) : diagonal K (Star.star a) = Star.star (diagonal K a) :=
    (star_diagonal K a).symm
  have eq : ((X⁻¹).val * Y.val.map (diagonal K))ᴴ * ((X⁻¹).val * Y.val.map (diagonal K)) =
      (gram Y).map (diagonal K) := by
    have inv : (X⁻¹).valᴴ * (X⁻¹).val = 1 := (X⁻¹).property.1
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (X⁻¹).valᴴ, inv, Matrix.one_mul,
      gram, Matrix.map_mul, Matrix.conjTranspose_map _ adj]
  have bound := integral_square h
  rw [eq] at bound
  exact (diagonal_iff K _).mp (bound i j)

omit [StarRing K] in
theorem rational_clear (T : BasisMatrix K ι) {r : ℕ}
    (h : ∀ i j, ∃ a : 𝓞 K, (r : K) * T.val i j = a.val) :
    Clears (r : 𝓞 K) (T.val.map (diagonal K)) := by
  intro i j
  change diagonal K (r : K) * diagonal K (T.val i j) ∈ integers K
  rw [← map_mul]
  exact (diagonal_iff K _).mpr (h i j)

end Inequality.Ramification.Frames
end
