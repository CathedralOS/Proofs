import Secants

namespace Poincare.Secants
open Set

theorem ray {x y : ℂ} (he : x.im = y.im) : ∃ c : ℝ, 0 < c ∧
    Complex.exp x = c • Complex.exp y := by
  have h : ((x.re - y.re : ℝ) : ℂ) + y = x := by
    apply Complex.ext
    · simp
    · simp [he]
  exact ⟨_, Real.exp_pos (x.re - y.re), by
    rw [Complex.real_smul, Complex.ofReal_exp, ← Complex.exp_add, h]⟩

theorem coincidence {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {R : ℝ} (hR : 0 ≤ R) (h : f 0 ≤ g 0 ∧ g R ≤ f R ∨ g 0 ≤ f 0 ∧ f R ≤ g R) :
    ∃ t ∈ Icc 0 R, f t = g t := by
  have h0 : (0 : ℝ) ∈ Icc 0 R := left_mem_Icc.mpr hR
  have h1 : R ∈ Icc 0 R := right_mem_Icc.mpr hR
  rcases h with h|h
  · exact isPreconnected_Icc.intermediate_value₂ h0 h1 hf.continuousOn hg.continuousOn h.1 h.2
  · exact isPreconnected_Icc.intermediate_value₂ h1 h0 hf.continuousOn hg.continuousOn h.2 h.1

/-- The two half-period secants of a first periodic return are opposite.
Their lifted arguments must agree somewhere by the intermediate value theorem. -/
theorem aperiodic (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hn : ∀ z, v z ≠ 0) (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    {z : ℂ} {T : ℝ} (hT : 0 < T) (free : ∀ u ∈ Ioo 0 T, φ u z ≠ z) : φ T z ≠ z := by
  intro period
  let R := T / 2
  have hR : 0 < R := half_pos hT
  have two : R + R = T := add_halves _
  obtain ⟨V, L, _, hL, _, base, chord⟩ := lift φ hv hn hd hR.le
    (fun u hu ↦ free u ⟨hu.1, hu.2.trans_lt (half_lt_self hT)⟩)
  have shift (t : ℝ) : φ (t + T) z = φ t z := by rw [φ.map_add, period]
  have same : L (T, R) = L (0, R) := by
    have h0 : L (T, 0) = L (0, 0) := by rw [base, base, period, φ.map_zero_apply]
    have he (u : ℝ) (hu : u ∈ Icc 0 R) : Complex.exp (L (T, u)) = Complex.exp (L (0, u)) := by
      rcases hu.1.eq_or_lt with e|e
      · rw [← e, h0]
      apply smul_right_injective ℂ e.ne'
      change u • Complex.exp (L (T, u)) = u • Complex.exp (L (0, u))
      rw [chord T u hu, chord 0 u hu, add_comm T, shift, zero_add, period, φ.map_zero_apply]
    exact Complex.isCoveringMap_exp.eqOn_of_comp_eqOn isPreconnected_Icc
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn
      (hL.comp (continuous_const.prodMk continuous_id)).continuousOn
      (fun u hu ↦ Subtype.ext (he u hu)) (left_mem_Icc.mpr hR.le) h0 (right_mem_Icc.mpr hR.le)
  let f (t : ℝ) := (L (t, R)).im
  have hf : Continuous f := Complex.continuous_im.comp (hL.comp (continuous_id.prodMk continuous_const))
  obtain ⟨t, _, ht⟩ := coincidence hf (hf.comp (continuous_id.add continuous_const))
    (g := fun t ↦ f (t + R)) hR.le (by
      rw [zero_add, two, show f T = f 0 from congrArg Complex.im same]
      exact (le_total (f 0) (f R)).imp (fun h ↦ ⟨h, h⟩) (fun h ↦ ⟨h, h⟩))
  obtain ⟨c, hc, he⟩ := ray ht
  have opp : (R * (c + 1)) • Complex.exp (L (t + R, R)) = 0 := by
    rw [mul_smul, add_smul, one_smul, ← he, smul_add,
      chord t R (right_mem_Icc.mpr hR.le), chord (t + R) R (right_mem_Icc.mpr hR.le),
      add_assoc t R, two, shift]
    abel
  exact smul_ne_zero (mul_pos hR (add_pos hc zero_lt_one)).ne' (Complex.exp_ne_zero _) opp

end Poincare.Secants
