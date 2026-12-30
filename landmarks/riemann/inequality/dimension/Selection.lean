
noncomputable section
namespace Inequality.Spread
open Real Module New LinearMap

-- Precomposing every translate with the same surjection preserves every
-- range. Apply the selection bound at the dimension in its contraction rate.
theorem fullCount {s t : ℕ} {L : ℝ} {W : System s t} [Group W.G] [Fintype W.G]
    {S T : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (hl : 45 ≤ L) (w : Witness W (exp L) S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * finrank ℂ S ≤ 2 * t * (2 * L - 1 / 2) ∧
      (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have ht := (roundedEnough hl w).1
  have hb : 2 ≤ exp L := by linarith [add_one_le_exp L]
  have spread := isSpread_of_second_moment w.unitary w.symmetric w.commutes
    (show 0 ≤ (8 * exp L ^ 2)⁻¹ by positivity) w.near w.moment
  have choose := step hb ht _ spread w.cut w.injective w.codim w.basis W.maps w.ranges
  have small : s ≤ finrank ℂ S := by
    simpa [Vec] using LinearMap.finrank_le_finrank_of_injective w.injective
  let drop : Vec (finrank ℂ S) →ₗ[ℂ] Vec s :=
    { toFun := fun v i => v (Fin.castLE small i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have onto : range drop = ⊤ := by
    apply range_eq_top.mpr
    intro v
    refine ⟨fun i => if h : i.val < s then v ⟨i.val, h⟩ else 0, ?_⟩
    ext i
    simp [drop, i.isLt]
  have eq (g : W.G) : range (W.maps g ∘ₗ drop) = range (W.maps g) :=
    range_comp_of_range_eq_top _ onto
  obtain ⟨u, card, many⟩ := roundedFamily hl ht w.positive le_rfl
    (fun g => W.maps g ∘ₗ drop) (by simpa only [eq] using choose)
  have same : (⨆ g ∈ u, range (W.maps g ∘ₗ drop)) = ⨆ g ∈ u, range (W.maps g) := by
    simp only [eq]
  rw [same] at many
  exact ⟨ht, u, card, many⟩

end Inequality.Spread
end
