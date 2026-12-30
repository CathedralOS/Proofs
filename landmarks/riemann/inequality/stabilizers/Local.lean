noncomputable section
namespace Inequality.Stabilizers
open New Module LinearMap Real
open scoped InnerProductSpace

variable {s t : ℕ} {b : ℝ}

-- The full source has dimension p and the target has dimension d.
-- The product degree * volume occurs in opposite positions in the
-- principal-space dimension and the main term of the second moment.
structure Estimate {G : Type} [Group G] [Fintype G] (I : Type) [Fintype I] [Nonempty I]
    (β : G → ℝ) (b : ℝ) (p d : ℕ) where
  frames : Frames G I
  degree : ℝ
  volume : ℝ
  degree_pos : 0 < degree
  volume_pos : 0 < volume
  dimension : (d : ℝ) ≤ Fintype.card G * degree * volume
  sections : frames.Local β b ((p : ℝ) ^ 2 / (degree * volume))

theorem Estimate.weighted {G I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    {β : G → ℝ} {p d : ℕ} (est : Estimate I β b p d) (hb : 2 ≤ b)
    (nonneg : ∀ g, 0 ≤ β g) :
    (d : ℝ) * ∑ g, β g ≤ Fintype.card G * ((1 + 5 / b ^ 4) * (p : ℝ) ^ 2) := by
  have hd := est.degree_pos
  have hv := est.volume_pos
  have bp := two_pos.trans_le hb
  have sum := Frames.total hb (by positivity) nonneg est.sections
  refine (mul_le_mul est.dimension sum (Finset.sum_nonneg fun g _ => nonneg g)
    (by positivity)).trans_eq ?_
  field_simp

-- Same system and coordinate maps as Spread.Witness. The global moment
-- field is replaced by the local bounds for its actual translate weights.
structure LocalData (W : System s t) [Group W.G] [Fintype W.G] (b : ℝ)
    (S T I : Type) [Fintype I] [Nonempty I]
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
  data : Estimate I (fun g => hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2)
    b (finrank ℂ S) (finrank ℂ (range pr))
  cut : Vec s →ₗ[ℂ] S
  injective : Function.Injective cut
  codim : (finrank ℂ S : ℝ) - s ≤ (b ^ 8)⁻¹ * finrank ℂ S
  basis : (range pr) ≃ₗ[ℂ] Vec t
  ranges : ∀ g, (W.maps g).range =
    (basis.toLinearMap ∘ₗ (pr.rangeRestrict ∘ₗ ρ g ∘ₗ B) ∘ₗ cut).range

variable {W : System s t} [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

def LocalData.witness (a : LocalData W b S T I) (hb : 7 ≤ b) : Spread.Witness W b S T :=
  { a with
    moment := by
      have bp : 0 < b := by linarith
      have bound : 5 / b ^ 4 ≤ (8 * b ^ 2)⁻¹ := by field_simp; nlinarith
      exact (a.data.weighted (by linarith) (fun g => sq_nonneg _)).trans (by gcongr) }

theorem enough {L : ℝ} (hl : 45 ≤ L) (a : LocalData W (exp L) S T I) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * s ≤ 2 * t * (2 * L - 1 / 2) ∧
      (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) :=
  Spread.roundedEnough hl (a.witness (by linarith [add_one_le_exp L]))

theorem comparison20 {L e r : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e)
    (a : LocalData W (exp L) S T I)
    (spans : Submodule.span ℂ (W.short r (L * e)) = ⊤)
    (single : ∀ g, ∀ {J : Type} [Fintype J] (y : J → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * e)))
    (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
      LinearIndependent ℂ y → (1 - 4 / exp L ^ 2) * t ≤ n →
      W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * (L * e)) ≤ c + 2 * δ) :
    r ≤ 20 * (L * e) :=
  Spread.comparison20 hl he (a.witness (by linarith [add_one_le_exp L])) spans single long

end Inequality.Stabilizers
end
