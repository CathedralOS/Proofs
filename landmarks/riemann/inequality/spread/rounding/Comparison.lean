noncomputable section
namespace Inequality.Spread
open Real Module Submodule New
open LinearMap

-- The old budget20Fails uses a looser logarithmic count and a fixed share.
-- The rounded count and exact share leave at least two units of slack.
theorem budget20 {L e : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e) :
    4 * (L * e) + 8 * (2 * L - 1 / 2) * e + 2 * e ≤
      (1 - 4 / exp L ^ 2) * (20 * (L * e)) := by
  have hb : 40 * L ≤ exp L ^ 2 := by
    have lin := add_one_le_exp L
    nlinarith [mul_nonneg (show 0 ≤ L by linarith) (show 0 ≤ L - 40 by linarith)]
  have h : 4 * L + 8 * (2 * L - 1 / 2) + 2 ≤ (1 - 4 / exp L ^ 2) * (20 * L) := by
    field_simp
    linarith only [hb]
  linarith only [mul_le_mul_of_nonneg_right h he]

-- Test the same revised error expression at e = 1. This is a limit of
-- the estimate, not a lower bound on the actual remainder.
theorem budget19Fails {L : ℝ} (hl : 45 ≤ L) :
    (1 - 4 / exp L ^ 2) * (19 * L) < 4 * L + 8 * (2 * L - 1 / 2) := by
  have pos : 0 < L := by linarith
  have h : (1 - 4 / exp L ^ 2) * (19 * L) ≤ 19 * L :=
    mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity))
  linarith

variable {s t : ℕ} {L : ℝ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

theorem roundedEnough (hl : 45 ≤ L) (w : Witness W (exp L) S T) :
    0 < t ∧ ∃ u : Finset W.G,
      (u.card : ℝ) * s ≤ 2 * t * (2 * L - 1 / 2) ∧
      (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range) := by
  have hb : 2 ≤ exp L := by linarith [add_one_le_exp L]
  have spread := isSpread_of_second_moment w.unitary w.symmetric w.commutes
    (show 0 ≤ (8 * exp L ^ 2)⁻¹ by positivity) w.near w.moment
  have ht : 0 < t := by
    by_contra! h
    have zero : finrank ℂ (range w.pr) = 0 := by
      simpa [Vec, Nat.eq_zero_of_le_zero h] using w.basis.finrank_eq
    obtain ⟨g, hg⟩ := spread ⊤
    simp only [Submodule.comap_top, zero, Nat.cast_zero, div_zero, add_zero] at hg
    have small : 1 / 2 + 3 / 2 * (8 * exp L ^ 2)⁻¹ < 1 := by field_simp; nlinarith
    apply not_lt_of_ge hg
    exact (mul_lt_of_lt_one_left (show (0 : ℝ) < finrank ℂ S by exact_mod_cast w.positive)
      small).trans_eq (congrArg (Nat.cast : ℕ → ℝ) (finrank_top ℂ S).symm)
  have small : s ≤ finrank ℂ S := by
    simpa [Vec] using LinearMap.finrank_le_finrank_of_injective w.injective
  exact ⟨ht, roundedFamily hl ht w.positive small W.maps
    (step hb ht _ spread w.cut w.injective w.codim w.basis W.maps w.ranges)⟩

theorem comparison20 {L e r : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e)
    (w : Witness W (exp L) S T)
    (spans : span ℂ (W.short r (L * e)) = ⊤)
    (single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * e)))
    (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
      LinearIndependent ℂ y → (1 - 4 / exp L ^ 2) * t ≤ n →
      W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * (L * e)) ≤ c + 2 * δ) :
    r ≤ 20 * (L * e) := by
  have hb : 46 ≤ exp L := by linarith [add_one_le_exp L]
  obtain ⟨ht, u, card, fill⟩ := roundedEnough hl w
  let images := ⋃ g ∈ u, W.maps g '' W.short r (L * e)
  let n := finrank ℂ (span ℂ images)
  have spanEq : span ℂ images = ⨆ g ∈ u, (W.maps g).range := by
    simp only [images, span_iUnion₂, span_image, spans, Submodule.map_top]
  have many : (1 - 4 / exp L ^ 2) * t ≤ n := by unfold n; rwa [spanEq]
  obtain ⟨y, hy, _, independent⟩ := exists_fun_fin_finrank_span_eq ℂ images
  have small : n ≤ t := by simpa [n, Vec] using independent.fintype_card_le_finrank
  have chosen (i : Fin n) : ∃ g ∈ u, y i ∈ W.maps g '' W.short r (L * e) := by
    simpa only [images, Set.mem_iUnion, exists_prop] using hy i
  have cov : W.Covolume y (n * (W.main - r + L * e)) := by
    apply W.covolume
    intro i σ
    obtain ⟨g, _, v, ⟨_, hv⟩, eq⟩ := chosen i
    rw [← eq]
    exact hv g σ
  have full (i : Fin n) : ∃ g ∈ u, y i ∈ W.maps g '' W.integral := by
    obtain ⟨g, hg, v, ⟨hv, _⟩, eq⟩ := chosen i
    exact ⟨g, hg, v, hv, eq⟩
  have index := Places.union (image := fun g => W.maps g '' W.integral) u single y full
  have fee := mul_le_mul_of_nonneg_right card he
  have tp : 0 < (t : ℝ) := by exact_mod_cast ht
  have share : 0 < 1 - 4 / exp L ^ 2 := by
    have big : 4 < exp L ^ 2 := by nlinarith
    exact sub_pos.mpr ((div_lt_one (by positivity)).mpr big)
  have hn : (t : ℝ) * (1 - 4 / exp L ^ 2) ≤ n := by rwa [mul_comm]
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have pl : 0 ≤ L := by linarith
  refine Transported.cancel_average ℝ (· ≤ ·) (0 < ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ h => add_le_add_left h _)
    (fun _ _ _ h => le_of_add_le_add_left h)
    0 n t (W.main + L * e) r (4 * (L * e) + 8 * (2 * L - 1 / 2) * e)
    (1 - 4 / exp L ^ 2) (20 * (L * e))
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
    (fun a b c => (mul_assoc a b c).symm.le) (fun _ _ _ h u => le_of_mul_le_mul_left u h)
    hn (by exact_mod_cast small) hn' tp.le
    (add_nonneg W.sign (by positivity)) (by positivity) ((le_add_of_nonneg_right (by positivity)).trans (budget20 hl he)) ?_
  linarith only [long independent many index cov, fee]

end Inequality.Spread
end
