import Periodic

namespace Poincare.Secants
open Set

private theorem between {x y z w : ℂ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h₁ : a • w = y - x) (h₂ : b • w = z - y) : y ∈ segment ℝ x z := by
  rw [segment_eq_image']
  refine ⟨a / (a + b), ⟨(div_pos ha (add_pos ha hb)).le,
    (div_le_one (add_pos ha hb)).mpr (le_add_of_nonneg_right hb.le)⟩, ?_⟩
  have h : z - x = (a + b) • w := by rw [add_smul, h₁, h₂]; abel
  change x + (a / (a + b)) • (z - x) = y
  rw [h, smul_smul, div_mul_cancel₀ _ (add_pos ha hb).ne', h₁]
  abel

/-- An orbit cannot return to a segment strictly transverse to the field
without first intersecting the segment at some intermediate time. -/
theorem hit (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hn : ∀ z, v z ≠ 0) (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {z : ℂ} {T : ℝ} (hT : 0 < T)
    (trans : ∀ x ∈ segment ℝ z (φ T z), ∀ c : ℝ, v x ≠ c • (φ T z - z)) :
    ∃ t ∈ Ioo 0 T, φ t z ∈ segment ℝ z (φ T z) := by
  by_contra! avoid
  have free (u : ℝ) (hu : u ∈ Ioo 0 T) : φ u z ≠ z := by
    intro he
    apply avoid u hu
    rw [he]
    exact left_mem_segment ..
  have step (u : ℝ) (hu : u ∈ Ioc 0 T) : φ u z ≠ z := by
    rcases hu.2.eq_or_lt with rfl|hu'
    · exact aperiodic φ hv hn hd hT free
    · exact free u ⟨hu.1, hu'⟩
  obtain ⟨V, L, hV, hL, expV, base, chord⟩ := lift φ hv hn hd hT.le step
  have allChord : T • Complex.exp (L (0, T)) = φ T z - z := by
    simpa only [zero_add, φ.map_zero_apply] using chord 0 T (right_mem_Icc.mpr hT.le)
  have sep (x : ℂ) (hx : x ∈ segment ℝ z (φ T z)) : (V x).im ≠ (L (0,T)).im := by
    intro he
    obtain ⟨r, _, hr⟩ := ray he
    apply trans x hx (r / T)
    rw [← allChord, smul_smul, div_mul_cancel₀ _ hT.ne', ← hr, expV]
  have hseg : IsPreconnected (segment ℝ z (φ T z)) := (convex_segment _ _).isPreconnected
  have side (x y : ℂ) (hx : x ∈ segment ℝ z (φ T z)) (hy : y ∈ segment ℝ z (φ T z))
      (hx' : (V x).im ≤ (L (0, T)).im) : (V y).im ≤ (L (0, T)).im := by
    by_contra! h
    obtain ⟨w, hw, he⟩ := hseg.intermediate_value hx hy
      (Complex.continuous_im.comp hV).continuousOn
      (show (L (0, T)).im ∈ Icc (V x).im (V y).im from ⟨hx', h.le⟩)
    exact sep w hw he
  let f (t : ℝ) := (L (0, t)).im
  let g (t : ℝ) := (L (t, T - t)).im
  have hf : Continuous f := Complex.continuous_im.comp (hL.comp (continuous_const.prodMk continuous_id))
  have hg : Continuous g := Complex.continuous_im.comp
    (hL.comp (continuous_id.prodMk (continuous_const.sub continuous_id)))
  obtain ⟨t, ht, equal⟩ := coincidence hf hg hT.le (by
    dsimp only [f, g]
    rw [sub_zero, sub_self, base, base, φ.map_zero_apply]
    rcases le_total (V z).im (L (0,T)).im with h|h
    · exact .inl ⟨h, side _ _ (left_mem_segment ..) (right_mem_segment ..) h⟩
    · refine .inr ⟨h, ?_⟩
      by_contra! h'
      exact sep z (left_mem_segment ..) (le_antisymm
        (side _ _ (right_mem_segment ..) (left_mem_segment ..) h'.le) h))
  have ti : t ∈ Ioo 0 T := by
    dsimp only [f, g] at equal
    constructor
    · exact ht.1.lt_of_ne (by
        intro e
        rw [← e, sub_zero, base, φ.map_zero_apply] at equal
        exact sep z (left_mem_segment ..) equal)
    · exact ht.2.lt_of_ne (by
        intro e
        rw [e, sub_self, base] at equal
        exact sep _ (right_mem_segment ..) equal.symm)
  obtain ⟨c, hc, same⟩ := ray equal
  apply avoid t ti
  refine between (w := Complex.exp (L (t, T - t))) (mul_pos ti.1 hc) (sub_pos.mpr ti.2) ?_ ?_
  · rw [mul_smul, ← same, chord 0 t ht, zero_add, φ.map_zero_apply]
  · rw [chord t (T - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩, show t + (T - t) = T by ring]

end Poincare.Secants
