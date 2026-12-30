noncomputable section
namespace Inequality.Spread
open New Real Module LinearMap
open scoped InnerProductSpace

variable {s t : ℕ} {b : ℝ}

-- The coordinate maps can differ by a nonzero normalization. Only their
-- ranges are used, while the moment assumptions concern the full source S.
structure Witness (W : System s t) [Group W.G] [Fintype W.G] (b : ℝ)
    (S T : Type)
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T] where
  positive : 0 < finrank ℂ S
  ρ : Representation ℂ W.G T
  unitary : ∀ (g : W.G) (x y : T), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ
  pr : T →ₗ[ℂ] T
  symmetric : pr.IsSymmetricProjection
  commutes : ∀ g, Commute pr (ρ g)
  B : S →ₗ[ℂ] T
  near : IsNearIsometry (pr ∘ₗ B) (8 * b ^ 2)⁻¹
  moment : finrank ℂ (range pr) * ∑ g : W.G, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2 ≤
    Fintype.card W.G * ((1 + (8 * b ^ 2)⁻¹) * finrank ℂ S ^ 2)
  cut : Vec s →ₗ[ℂ] S
  injective : Function.Injective cut
  codim : (finrank ℂ S : ℝ) - s ≤ (b ^ 8)⁻¹ * finrank ℂ S
  basis : (range pr) ≃ₗ[ℂ] Vec t
  ranges : ∀ g, (W.maps g).range =
    (basis.toLinearMap ∘ₗ (pr.rangeRestrict ∘ₗ ρ g ∘ₗ B) ∘ₗ cut).range

variable {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

theorem enough (hb : 2 ≤ b) (w : Witness W b S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * s ≤ 2 * t * log (1 + 2 * b ^ 2) ∧
      (1 - 4 / b ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have bp := two_pos.trans_le hb
  have spread := isSpread_of_second_moment w.unitary w.symmetric w.commutes
    (show 0 ≤ (8 * b ^ 2)⁻¹ by positivity) w.near w.moment
  have ht : 0 < t := by
    by_contra! h
    have zero : finrank ℂ (range w.pr) = 0 := by
      simpa [Vec, Nat.eq_zero_of_le_zero h] using w.basis.finrank_eq
    obtain ⟨g, hg⟩ := spread ⊤
    simp only [Submodule.comap_top, zero, Nat.cast_zero, div_zero, add_zero] at hg
    have small : 1 / 2 + 3 / 2 * (8 * b ^ 2)⁻¹ < 1 := by field_simp; nlinarith
    apply not_lt_of_ge hg
    exact (mul_lt_of_lt_one_left (show (0 : ℝ) < finrank ℂ S by exact_mod_cast w.positive)
      small).trans_eq (congrArg (Nat.cast : ℕ → ℝ) (finrank_top ℂ S).symm)
  have small : s ≤ finrank ℂ S := by
    simpa [Vec] using LinearMap.finrank_le_finrank_of_injective w.injective
  exact ⟨ht, few hb ht w.positive small W.maps
    (step hb ht _ spread w.cut w.injective w.codim w.basis W.maps w.ranges)⟩

theorem bounds {r loss unit : ℝ} (hb : 2 ≤ b) (w : Witness W b S T)
    (span : Submodule.span ℂ (W.short r loss) = ⊤)
    (single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * unit)))
    (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
      LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
      W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ) :
    W.Bounds b r loss unit := by
  obtain ⟨ht, u, card, rank⟩ := enough hb w
  refine ⟨span, ⟨ht, u, card.trans ?_, rank⟩, single, long⟩
  exact mul_le_mul_of_nonneg_right (by gcongr; norm_num)
    (log_nonneg (by nlinarith [sq_nonneg b]))

end Inequality.Spread
end
