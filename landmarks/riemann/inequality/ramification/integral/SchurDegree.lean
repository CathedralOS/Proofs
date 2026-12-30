import ArithmeticSchur

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Joint central weight on the entries, with no determinant factor. -/
def centralWeight (z : E D) := ∏ τ, conjugateAt D τ z ^ degree D τ

theorem arithmetic_scale (z : E D) (A : Mat D (E D)) :
    arithmeticSchur D (z • A) = centralWeight D z • arithmeticSchur D A := by
  ext s t
  simp only [arithmeticSchur, centralWeight, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro τ _
  have linear : (z • A).map (conjugateAt D τ) = conjugateAt D τ z • A.map (conjugateAt D τ) := by
    ext i j
    exact map_mul (conjugateAt D τ) z (A i j)
  rw [linear, scale_orbit]

def totalDegree := longOrder D * (active D).card

theorem degree_sum : ∑ τ, degree D τ = totalDegree D := by
  unfold Weights.degree totalDegree
  rw [← Finset.sum_filter, show Finset.univ.filter (· ∈ active D) = active D by ext; simp,
    Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem central_nat (r : ℕ) : centralWeight D r = (r : E D) ^ totalDegree D := by
  simp only [centralWeight, map_natCast, Finset.prod_pow_eq_pow_sum, degree_sum]

theorem central_base (z : QuadField P.d) :
    fixedLift D (centralWeight D (algebraMap (QuadField P.d) (E D) z)) =
      Star.star z.val ^ totalDegree D := by
  simp only [centralWeight, map_prod, map_pow, conjugateAt_apply, complexAt_base,
    Finset.prod_pow_eq_pow_sum, degree_sum]

end Inequality.Ramification.Symmetric
end
