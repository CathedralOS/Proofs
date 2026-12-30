import AxisRounding

noncomputable section
namespace Inequality.Covering
open Module Submodule LinearMap.BilinForm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Module.Finite ℝ E]

/-- A bound on the covering radius in terms of the minimum of the dual.
    One rounding error contributes at each dimension. -/
theorem covering (L : Submodule ℤ E) {ρ : ℝ} (hρ : 0 < ρ)
    (dual : ∀ y ∈ dualSubmodule (innerₗ E) L, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ L, (ρ * ‖u - x‖) ^ 2 ≤ squares (finrank ℝ E) := by
  induction dim : finrank ℝ E generalizing E with
  | zero =>
    exact ⟨0, zero_mem L, by simp [finrank_zero_iff_forall_zero.mp dim u, squares]⟩
  | succ n ih =>
    obtain ⟨b, hb, ne, short⟩ := New.weak_transference L hρ dual (by omega)
    let project := (ℝ ∙ b)ᗮ.orthogonalProjectionOnto
    let image := L.map (project.toLinearMap.restrictScalars ℤ)
    have lower (y : (ℝ ∙ b)ᗮ) (hy : y ∈ dualSubmodule (innerₗ _) image) (ny : y ≠ 0) :
        ρ ≤ ‖y‖ := by
      refine dual y (fun z hz => ?_) (by simpa using ny)
      simpa [project] using hy _ ⟨z, hz, rfl⟩
    have : Fact (finrank ℝ E = n + 1) := ⟨dim⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, close⟩ :=
      ih image lower (project u) (finrank_orthogonal_span_singleton ne)
    change (ρ * ‖project u - project x‖) ^ 2 ≤ squares n at close
    rw [← map_sub] at close
    obtain ⟨k, pyth⟩ := round_axis b (u - x)
    refine ⟨x + k • b, add_mem hx (smul_mem _ _ hb), ?_⟩
    rw [← sub_sub]
    rw [dim] at short
    exact step ρ _ _ _ n hρ (norm_nonneg b) pyth close short

theorem squares_le (n : ℕ) : squares n ≤ (n : ℝ) ^ 3 := by
  calc
    _ ≤ ∑ _i ∈ Finset.range n, (n : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      exact pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hi)) _
    _ = _ := by simp [pow_succ, mul_comm]

theorem radius (L : Submodule ℤ E) {ρ : ℝ} (hρ : 0 < ρ)
    (dual : ∀ y ∈ dualSubmodule (innerₗ E) L, y ≠ 0 → ρ ≤ ‖y‖) (u : E) :
    ∃ x ∈ L, ‖u - x‖ ≤ Real.sqrt (squares (finrank ℝ E)) / ρ := by
  obtain ⟨x, hx, bound⟩ := covering L hρ dual u
  refine ⟨x, hx, (le_div_iff₀ hρ).mpr ?_⟩
  rw [mul_comm]
  exact Real.le_sqrt_of_sq_le bound

end Inequality.Covering
end
