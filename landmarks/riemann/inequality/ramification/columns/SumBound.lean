import Scalar

noncomputable section
namespace Inequality.Ramification.ColumnBounds
open Module Finset
open scoped Classical
open Matrix
open scoped ComplexOrder
variable {s t : ℕ} {ι : Type} [Fintype ι] (W : System s t)

/-- The cost of summing n vectors is at most n times the sum of their
    costs. The matrix may have a kernel. -/
theorem cost_sum (v : ι → Vec t) (σ : ℂ ≃+* ℂ) :
    W.size (∑ i, v i) σ ≤ Fintype.card ι * ∑ i, W.size (v i) σ := by
  let z := fun i => W.coord σ (v i)
  let b := fun i j => (Star.star (z i) ⬝ᵥ W.matrix *ᵥ z j).re
  have pair (i j) : b i j + b j i ≤ b i i + b j j := by
    have pos := Complex.nonneg_iff.mp (W.positive.dotProduct_mulVec_nonneg (z i - z j))
    have le := pos.1
    simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re] at le
    dsimp only [b]
    linarith only [le]
  have add := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => pair i j))
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at add
  have swap : ∑ i, ∑ j, b j i = ∑ i, ∑ j, b i j := sum_comm
  have eq : W.coord σ (∑ i, v i) = ∑ i, z i := by
    ext j
    simp [System.coord, z]
  have expand : W.size (∑ i, v i) σ = ∑ i, ∑ j, b i j := by
    rw [System.size, eq, star_sum, mulVec_sum, sum_dotProduct, Complex.re_sum]
    simp only [b, dotProduct_sum, Complex.re_sum]
  rw [expand]
  change _ ≤ Fintype.card ι * ∑ i, b i i
  linarith only [add, swap]

theorem expansion (B : Basis ι ℂ (Vec s)) (T : Vec s →ₗ[ℂ] Vec t) (v : Vec s)
    (σ : ℂ ≃+* ℂ) {M : ℝ}
    (test : ∀ p, Fintype.card ι * W.size (T (B p)) σ ≤ M) :
    W.size (T v) σ ≤ (∑ p, ‖σ (B.repr v p)‖ ^ 2) * M := by
  have decomp : T v = ∑ p, B.repr v p • T (B p) := by
    simpa only [map_sum, map_smul] using congrArg T (B.sum_repr v).symm
  rw [decomp]
  refine (cost_sum W _ _).trans ?_
  rw [mul_sum, sum_mul]
  apply sum_le_sum
  intro p _
  rw [System.size_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (test p) (sq_nonneg _)

end Inequality.Ramification.ColumnBounds
end
