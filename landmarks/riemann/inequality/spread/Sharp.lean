noncomputable section
namespace Inequality.Spread
open Real Module Submodule

-- Keep the same fraction 499/500 as in Inequality.comparison.
theorem budget21 {L e : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e) :
    4 * (L * e) + 8 * log (1 + 2 * (exp L) ^ 2) * e ≤
      499 / 500 * (21 * (L * e)) := by
  have hb := one_le_exp (show 0 ≤ L by linarith)
  have cap : log (1 + 2 * (exp L) ^ 2) ≤ 2 * L + 2 := by
    calc
      _ ≤ log (3 * (exp L) ^ 2) := log_le_log (by positivity) (by nlinarith)
      _ = log 3 + 2 * L := by
        rw [log_mul (by norm_num) (by positivity), log_pow, log_exp]; norm_num
      _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h : 4 * L + 8 * log (1 + 2 * (exp L) ^ 2) ≤ (499 / 500) * (21 * L) := by
    linarith
  linarith only [mul_le_mul_of_nonneg_right h he]

-- Within this particular error estimate and share, 20 cannot replace 21.
theorem budget20Fails {L : ℝ} (hl : 45 ≤ L) :
    499 / 500 * (20 * L) < 4 * L + 8 * log (1 + 2 * exp L ^ 2) := by
  have h := log_le_log (by positivity : 0 < exp L ^ 2)
    (show exp L ^ 2 ≤ 1 + 2 * exp L ^ 2 by nlinarith [sq_nonneg (exp L)])
  rw [log_pow, log_exp] at h
  norm_num at h
  linarith

variable {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

-- Use the smaller finite family throughout the index and cancellation
-- steps. No caller needs to supply an independent selection hypothesis.
theorem comparison21 {L e r : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e)
    (w : Witness W (exp L) S T)
    (spans : span ℂ (W.short r (L * e)) = ⊤)
    (single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * e)))
    (long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
      LinearIndependent ℂ y → (1 - 4 / exp L ^ 2) * t ≤ n →
      W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * (L * e)) ≤ c + 2 * δ) :
    r ≤ 21 * (L * e) := by
  have hb : 46 ≤ exp L := by linarith [add_one_le_exp L]
  obtain ⟨ht, u, card, fill⟩ := enough (by linarith : 2 ≤ exp L) w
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
  have share : (499 : ℝ) / 500 ≤ 1 - 4 / (exp L) ^ 2 := by
    have big : 46 ^ 2 ≤ (exp L) ^ 2 := by gcongr
    have h : 4 / (exp L) ^ 2 ≤ (1 : ℝ) / 500 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hn : (t : ℝ) * (499 / 500) ≤ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right share tp.le).trans many
  have hn' : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  have pl : 0 ≤ L := by linarith
  refine Transported.cancel_average ℝ (· ≤ ·) (0 < ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ h => add_le_add_left h _)
    (fun _ _ _ h => le_of_add_le_add_left h)
    0 n t (W.main + L * e) r (4 * (L * e) + 8 * log (1 + 2 * (exp L) ^ 2) * e)
    (499 / 500) (21 * (L * e))
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
    (fun a b c => (mul_assoc a b c).symm.le) (fun _ _ _ h u => le_of_mul_le_mul_left u h)
    hn (by exact_mod_cast small) hn' tp.le
    (add_nonneg W.sign (by positivity)) (by positivity) (budget21 hl he) ?_
  linarith only [long independent many index cov, fee]

end Inequality.Spread
end
