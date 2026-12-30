import CoefficientAction

noncomputable section
namespace Inequality.Ramification.Coefficients
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Module Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff)) (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    {d : ℕ} (ρ : Representation ℂ (standardLevel D hl).rational (Vec d))

theorem dimension :
    finrank ℂ ((standardLevel D hl).forms ρ) = Nat.card (standardLevel D hl).Points * d := by
  let L := standardLevel D hl
  have : Finite L.Points := Grid.finite D hl
  let _ := Fintype.ofFinite L.Points
  rw [(L.evaluate ρ).finrank_eq]
  rw [Module.finrank_pi_fintype]
  simp [Vec, L, Nat.card_eq_fintype_card]

theorem dimension_bounds (hd : 0 < d) :
    ∃ r : ℕ, 0 < r ∧ Uniform D r ∧
      0 < finrank ℂ ((standardLevel D hl).forms ρ) ∧
      finrank ℂ ((standardLevel D hl).forms ρ) ≤ capacity D (r : O D) * d := by
  have : Finite (standardLevel D hl).Points := Grid.finite D hl
  have : Nonempty (standardLevel D hl).Points := ⟨(standardLevel D hl).point 1⟩
  obtain ⟨r, hr, uniform, bound⟩ := Grid.class_number D hl
  rw [dimension]
  exact ⟨r, hr, uniform, Nat.mul_pos Nat.card_pos hd, Nat.mul_le_mul_right _ bound⟩

/-- This gives a concrete nonzero space of forms from a complex embedding,
    without making any Hecke or spectral claim about that space. -/
theorem standard_forms :
    ∃ τ : Representation ℂ (standardLevel D hl).rational (Vec (width D)),
      Function.Injective τ ∧ (standardLevel D hl).PreservesMass τ ∧
      0 < finrank ℂ ((standardLevel D hl).forms τ) := by
  obtain ⟨σ, _⟩ := NumberField.exists_conjugate_one_le_norm (one_ne_zero : (1 : O D) ≠ 0)
  let τ := action (atEmbedding D σ)
  obtain ⟨_, _, _, positive, _⟩ := dimension_bounds D hl τ (width_pos D hl)
  exact ⟨τ, faithful_embedding D σ, preserves_embedding D σ hl, positive⟩

theorem zero_dimensional (τ : Representation ℂ (standardLevel D hl).rational (Vec 0)) :
    finrank ℂ ((standardLevel D hl).forms τ) = 0 := by
  rw [dimension, mul_zero]

end Inequality.Ramification.Coefficients
end
