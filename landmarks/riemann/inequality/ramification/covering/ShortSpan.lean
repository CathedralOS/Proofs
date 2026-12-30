import ProjectionSteps

noncomputable section
namespace Inequality.Covering
open Module Submodule LinearMap.BilinForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E]

/-- Every ball of radius r meets S. Vectors of length at most R from
    S span as soon as R exceeds the diameter of one such ball. -/
theorem span_above_diameter {S : Set E} {r R : ℝ} (hr : 0 ≤ r) (large : 2 * r < R)
    (cover : ∀ u : E, ∃ x ∈ S, ‖u - x‖ ≤ r) :
    span ℝ {x ∈ S | ‖x‖ ≤ R} = ⊤ := by
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro y hy
  by_contra ne
  let u := ((R - r) / ‖y‖) • y
  have len : ‖u‖ = R - r := by
    rw [show u = ((R - r) / ‖y‖) • y from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (by linarith) (norm_nonneg _)),
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr ne)]
  obtain ⟨x, hx, near⟩ := cover u
  have size : ‖x‖ ≤ R := by linarith [norm_sub_norm_le x u, norm_sub_rev x u]
  have inside : x ∈ span ℝ {v ∈ S | ‖v‖ ≤ R} := subset_span ⟨hx, size⟩
  have perp : inner ℝ u x = 0 := inner_left_of_mem_orthogonal inside (smul_mem _ _ hy)
  have cost := pow_le_pow_left₀ (norm_nonneg _) near 2
  rw [norm_sub_sq_real, perp, len] at cost
  nlinarith [sq_nonneg ‖x‖]

theorem short_span (L : Submodule ℤ E) {ρ R : ℝ} (hρ : 0 < ρ)
    (dual : ∀ y ∈ dualSubmodule (innerₗ E) L, y ≠ 0 → ρ ≤ ‖y‖)
    (large : 2 * (Real.sqrt (squares (finrank ℝ E)) / ρ) < R) :
    span ℝ {x ∈ L | ‖x‖ ≤ R} = ⊤ :=
  span_above_diameter (by positivity) large (radius L hρ dual)

theorem square_comparison {n : ℕ} (hn : 1 < n) :
    Real.sqrt (squares n) < (n : ℝ) ^ 2 := by
  have h : (1 : ℝ) < n := by exact_mod_cast hn
  apply (Real.sqrt_lt (by unfold squares; exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).mpr
  rw [← pow_mul]
  exact (squares_le n).trans_lt (pow_lt_pow_right₀ h (by decide))

/-- In one real dimension the two covering bounds coincide. -/
theorem one_dimensional : squares 1 = 1 := by norm_num [squares]

end Inequality.Covering
end
