noncomputable section
namespace Inequality.Covolume
open Module Submodule Real
variable {s t : ℕ} {W : System s t} {L e r x : ℝ}

-- Take one basis from the union. Record its index and covolume before
-- choosing a lower bound for the completed determinant.
theorem family (hl : 45 ≤ L) (he : 0 ≤ e)
    [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (w : Spread.Witness W (exp L) S T) (short : span ℂ (W.short r (L * e)) = ⊤)
    (d : Divisibility.Data W e) :
    0 < t ∧ ∃ (n : ℕ) (y : Fin n → Vec t) (δ : ℝ),
      LinearIndependent ℂ y ∧ (1 - 4 / exp L ^ 2) * t ≤ n ∧
      W.Covolume y (n * (W.main - r + L * e)) ∧ W.places.Index y δ ∧
      2 * δ ≤ t * (8 * (2 * L - 1 / 2) * e) := by
  obtain ⟨ht, u, card, fill⟩ := Spread.roundedEnough hl w
  let images := ⋃ g ∈ u, W.maps g '' W.short r (L * e)
  have full : span ℂ images = ⨆ g ∈ u, (W.maps g).range := by
    simp only [images, span_iUnion₂, span_image, short, Submodule.map_top]
  rw [← full] at fill
  obtain ⟨y, hy, _, independent⟩ := exists_fun_fin_finrank_span_eq ℂ images
  have chosen (i : Fin (finrank ℂ (span ℂ images))) :
      ∃ g ∈ u, y i ∈ W.maps g '' W.short r (L * e) := by
    simpa only [images, Set.mem_iUnion, exists_prop] using hy i
  have integral (i : Fin (finrank ℂ (span ℂ images))) :
      ∃ g ∈ u, y i ∈ W.maps g '' W.integral := by
    obtain ⟨g, hg, v, ⟨hv, _⟩, eq⟩ := chosen i
    exact ⟨g, hg, v, hv, eq⟩
  have index := Places.union (image := fun g => W.maps g '' W.integral) u
    (Divisibility.single d) y integral
  refine ⟨ht, _, y, _, independent, fill, W.covolume y _ ?_, index, ?_⟩
  · intro i σ
    obtain ⟨g, _, v, ⟨_, hv⟩, eq⟩ := chosen i
    rw [← eq]
    exact hv g σ
  · linarith only [mul_le_mul_of_nonneg_right card he]

theorem comparison18 (hl : 45 ≤ L) (hb : exp L ≤ e)
    (room : 4 * (2 * x ^ 2 + (exp L)⁻¹) ≤ exp L) (data : Inputs W (exp L) x r (L * e) e) :
    r ≤ 18 * (L * e) := by
  have big : 46 ≤ exp L := by linarith [add_one_le_exp L]
  have he := (exp_pos L).le.trans hb
  cases data with
  | intro action short d bounds =>
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, n, y, δ, hi, many, small, index, cost⟩ := family hl he witness short d
    have long := exact_long bounds (exp_pos L) room hi many index small
    have hn : n ≤ t := by simpa [Vec] using hi.fintype_card_le_finrank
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
      (add_nonneg W.sign (by positivity)) (by positivity) (budget18 hl he hb) ?_
    linarith only [long, cost]

end Inequality.Covolume
end
