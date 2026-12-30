import FirstVector

noncomputable section
namespace Inequality.Covering
open Module Submodule LinearMap.BilinForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The projection error and the rounding error lie in orthogonal spaces.
    Add their squared lengths by Pythagoras. -/
theorem round_axis (b v : E) :
    ∃ z : ℤ, ‖v - z • b‖ ^ 2 ≤
      ‖(ℝ ∙ b)ᗮ.orthogonalProjectionOnto v‖ ^ 2 + (‖b‖ / 2) ^ 2 := by
  let K := ℝ ∙ b
  let p := Kᗮ.orthogonalProjectionOnto v
  obtain ⟨t, ht⟩ := mem_span_singleton.mp (K.orthogonalProjectionOnto v).property
  have eq : (p : E) = v - t • b := by
    rw [ht]
    exact K.starProjection_orthogonal_val v
  let w := (t - ↑(round t)) • b
  have hw : w ∈ K := smul_mem _ _ (mem_span_singleton_self b)
  have orth : inner ℝ w (p : E) = 0 := p.property _ hw
  have e : v - round t • b = w + (p : E) := by
    rw [eq, ← Int.cast_smul_eq_zsmul ℝ]
    unfold w
    rw [sub_smul]
    abel
  have small : ‖w‖ ≤ ‖b‖ / 2 := by
    unfold w
    rw [norm_smul, Real.norm_eq_abs]
    nlinarith [mul_le_mul_of_nonneg_right (abs_sub_round t) (norm_nonneg b)]
  refine ⟨round t, ?_⟩
  rw [e, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ orth, ← sq, ← sq, add_comm]
  exact add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) small 2)

def squares (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, ((i : ℝ) + 1) ^ 2

theorem step (ρ x y z : ℝ) (n : ℕ) (hρ : 0 < ρ) (hz : 0 ≤ z)
    (pyth : x ^ 2 ≤ y ^ 2 + (z / 2) ^ 2)
    (previous : (ρ * y) ^ 2 ≤ squares n)
    (bound : z < 2 * ↑(n + 1 : ℕ) / ρ) : (ρ * x) ^ 2 ≤ squares (n + 1) := by
  have half : ρ * (z / 2) ≤ (n : ℝ) + 1 := by
    rw [lt_div_iff₀ hρ] at bound
    push_cast at bound
    linarith
  rw [squares, Finset.sum_range_succ]
  refine le_trans (b := (ρ * y) ^ 2 + (ρ * (z / 2)) ^ 2) ?_
    (add_le_add previous (pow_le_pow_left₀ (by positivity) half _))
  rw [mul_pow, mul_pow, mul_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left pyth (sq_nonneg _)

end Inequality.Covering
end
