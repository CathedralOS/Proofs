noncomputable section
namespace Inequality.Isometry
open New Module LinearMap Real Stabilizers
open scoped InnerProductSpace

variable {s t : ℕ} {b : ℝ}

-- The projector and its properties now come from the two factors.
structure Data (W : System s t) [Group W.G] [Fintype W.G] (b : ℝ)
    (S T I : Type) [Fintype I] [Nonempty I]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T] where
  positive : 0 < finrank ℂ S
  ρ : Representation ℂ W.G T
  B : S →ₗ[ℂ] T
  translates : Translates ρ B
  factors : Fin 2 → Factor translates b
  data : Estimate I (fun g => hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2)
    b (finrank ℂ S) (finrank ℂ (range (both factors)))
  cut : Vec s →ₗ[ℂ] S
  injective : Function.Injective cut
  codim : (finrank ℂ S : ℝ) - s ≤ (b ^ 8)⁻¹ * finrank ℂ S
  basis : (range (both factors)) ≃ₗ[ℂ] Vec t
  ranges : ∀ g, (W.maps g).range =
    (basis.toLinearMap ∘ₗ ((both factors).rangeRestrict ∘ₗ ρ g ∘ₗ B) ∘ₗ cut).range

variable {W : System s t} [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

def Data.localData (a : Data W b S T I) (hb : 5 ≤ b) : LocalData W b S T I :=
  { a with
    unitary := a.translates.unitary
    pr := both a.factors
    symmetric := both_projection a.factors
    commutes := both_commute a.factors
    near := (near a.factors (by linarith)).mono (by
      have bp : 0 < b := by linarith
      field_simp
      nlinarith) }

theorem enough {L : ℝ} (hl : 45 ≤ L) (a : Data W (exp L) S T I) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * s ≤ 2 * t * (2 * L - 1 / 2) ∧
      (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) :=
  Stabilizers.enough hl (a.localData (by linarith [add_one_le_exp L]))

theorem comparison20 {L e r : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e)
    (a : Data W (exp L) S T I)
    (spans : Submodule.span ℂ (W.short r (L * e)) = ⊤)
    (single : ∀ g, ∀ {J : Type} [Fintype J] (y : J → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * e)))
    (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
      LinearIndependent ℂ y → (1 - 4 / exp L ^ 2) * t ≤ n →
      W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * (L * e)) ≤ c + 2 * δ) :
    r ≤ 20 * (L * e) :=
  Stabilizers.comparison20 hl he (a.localData (by linarith [add_one_le_exp L])) spans single long

end Inequality.Isometry
end
