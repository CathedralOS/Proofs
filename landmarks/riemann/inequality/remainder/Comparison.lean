noncomputable section
namespace Inequality.Covolume
open Module Submodule Real
variable {s t : ℕ} {W : System s t} {L e r x : ℝ}

-- Select the basis only once. Both comparisons use the same short vectors
-- and determinant bound, with a different price for the chosen translates.
theorem compareFamily {charge price limit : ℝ} {d : Divisibility.Data W e}
    (hl : 45 ≤ L) (he : 0 ≤ e) (ht : 0 < t)
    (room : 4 * (2 * x ^ 2 + (exp L)⁻¹) ≤ exp L)
    (short : span ℂ (W.short r (L * e)) = ⊤) (bounds : Bounds d (exp L) x (L * e))
    (u : Finset W.G)
    (fill : (1 - 4 / exp L ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range))
    (single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
      (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y charge)
    (cost : 2 * (u.card * charge) ≤ t * price) (sign : 0 ≤ limit)
    (budget : 2 * (L * e) + 2 * exp L + price ≤ (1 - 4 / exp L ^ 2) * limit) :
    r ≤ limit := by
  have big : 46 ≤ exp L := by linarith [add_one_le_exp L]
  let images := ⋃ g ∈ u, W.maps g '' W.short r (L * e)
  have full : span ℂ images = ⨆ g ∈ u, (W.maps g).range := by
    simp only [images, span_iUnion₂, span_image, short, Submodule.map_top]
  rw [← full] at fill
  obtain ⟨y, hy, _, hi⟩ := exists_fun_fin_finrank_span_eq ℂ images
  have chosen (i : Fin (finrank ℂ (span ℂ images))) :
      ∃ g ∈ u, y i ∈ W.maps g '' W.short r (L * e) := by
    simpa only [images, Set.mem_iUnion, exists_prop] using hy i
  have integral (i : Fin (finrank ℂ (span ℂ images))) :
      ∃ g ∈ u, y i ∈ W.maps g '' W.integral := by
    obtain ⟨g, hg, v, ⟨hv, _⟩, eq⟩ := chosen i
    exact ⟨g, hg, v, hv, eq⟩
  have index := Places.union (image := fun g => W.maps g '' W.integral) u
    single y integral
  let n := finrank ℂ (span ℂ images)
  have many : (1 - 4 / exp L ^ 2) * t ≤ n := fill
  have small : W.Covolume y (n * (W.main - r + L * e)) := by
    apply W.covolume
    intro i σ
    obtain ⟨g, _, v, ⟨_, hv⟩, eq⟩ := chosen i
    rw [← eq]
    exact hv g σ
  have long := exact_long bounds (exp_pos L) room hi many index small
  have hn : n ≤ t := by simpa [Vec, n] using hi.fintype_card_le_finrank
  have ht' : 0 < (t : ℝ) := by exact_mod_cast ht
  have share : 0 < 1 - 4 / exp L ^ 2 :=
    sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith))
  have kept : (t : ℝ) * (1 - 4 / exp L ^ 2) ≤ n := by rwa [mul_comm]
  have positive : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) kept
  have pl : 0 ≤ L := by linarith
  refine Transported.cancel_average ℝ (· ≤ ·) (0 < ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ h => add_le_add_left h _)
    (fun _ _ _ h => le_of_add_le_add_left h)
    0 n t (W.main + L * e) r _ _ _
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun _ _ _ => mul_le_mul_of_nonneg_right)
    (fun a b c => (mul_assoc a b c).symm.le) (fun _ _ _ h u => le_of_mul_le_mul_left u h)
    kept (by exact_mod_cast hn) positive ht'.le
    (add_nonneg W.sign (by positivity)) sign budget ?_
  linarith only [long, cost]

theorem comparison18 (hl : 45 ≤ L) (hb : exp L ≤ e)
    (room : 4 * (2 * x ^ 2 + (exp L)⁻¹) ≤ exp L) (data : Inputs W (exp L) x r (L * e) e) :
    r ≤ 18 * (L * e) := by
  have big : 46 ≤ exp L := by linarith [add_one_le_exp L]
  have he := (exp_pos L).le.trans hb
  cases data with
  | intro action short d bounds =>
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Spread.roundedEnough hl witness
    have pl : 0 ≤ L := by linarith
    refine compareFamily hl he ht room short bounds u many (Divisibility.single d)
      ?_ (by positivity) (budget18 hl he hb)
    linarith only [mul_le_mul_of_nonneg_right card he]

end Inequality.Covolume
end
