import SingleBall

namespace Poincare.Singular
open Set Topology Metric Filter
open scoped ContDiff

/-- The radial factor can vanish at zero, but is positive away from zero. -/
structure Profile (w : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ w
  mono : MonotoneOn w (Ici 0)
  nonneg : 0 ≤ w 0
  pos : ∀ s, 0 < s → 0 < w s

noncomputable def radial (w : ℝ → ℝ) (x : Model) : Model :=
  w (‖x‖ ^ 2) • x

namespace Profile

variable {w : ℝ → ℝ} (h : Profile w)
include h

theorem smooth_radial : ContDiff ℝ ∞ (radial w) :=
  (h.smooth.comp (contDiff_norm_sq ℝ)).smul contDiff_id

theorem norm_radial (x : Model) : ‖radial w x‖ = w (‖x‖ ^ 2) * ‖x‖ := by
  have h0 := h.nonneg.trans (h.mono self_mem_Ici (sq_nonneg ‖x‖) (sq_nonneg ‖x‖))
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]

theorem increase {x y : Model} (hxy : ‖x‖ < ‖y‖) :
    ‖radial w x‖ < ‖radial w y‖ := by
  have hy := (norm_nonneg x).trans_lt hxy
  have le := h.mono (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) (pow_le_pow_left₀ (norm_nonneg _) hxy.le 2)
  rw [h.norm_radial, h.norm_radial]
  exact (mul_le_mul_of_nonneg_right le (norm_nonneg _)).trans_lt
    (mul_lt_mul_of_pos_left hxy (h.pos _ (pow_pos hy 2)))

theorem inj : Function.Injective (radial w) := by
  intro x y he
  have eq : ‖x‖ = ‖y‖ := le_antisymm
    (le_of_not_gt (fun lt ↦ (h.increase lt).ne (congrArg norm he.symm)))
    (le_of_not_gt (fun lt ↦ (h.increase lt).ne (congrArg norm he)))
  by_cases hy : y = 0
  · rw [hy, norm_zero, norm_eq_zero] at eq
    exact eq.trans hy.symm
  rw [radial, radial, eq] at he
  exact smul_right_injective _ (h.pos _ (pow_pos (norm_pos_iff.mpr hy) 2)).ne' he

/-- Search along the ray through y. Continuity and positivity give
a scalar whose radial image is y. -/
theorem onto : Function.Surjective (radial w) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by rw [radial, smul_zero, hy]⟩
  let R := max 1 (w (‖y‖ ^ 2))⁻¹
  have hr : 1 ≤ R := le_max_left _ _
  have hn : 0 ≤ R := zero_le_one.trans hr
  let f := fun t : ℝ ↦ w (‖t • y‖ ^ 2) * t
  have hf : Continuous f :=
    (h.smooth.continuous.comp ((continuous_id.smul continuous_const).norm.pow 2)).mul continuous_id
  have le : ‖y‖ ≤ ‖R • y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hn]
    exact le_mul_of_one_le_left (norm_nonneg _) hr
  have hw := h.mono (sq_nonneg ‖y‖) (sq_nonneg ‖R • y‖) (pow_le_pow_left₀ (norm_nonneg y) le 2)
  have low : 1 ≤ f R := by
    have hp := h.pos _ (pow_pos (norm_pos_iff.mpr hy) 2)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hn)
    rw [← div_le_iff₀' hp, one_div]
    exact le_max_right 1 _
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 R hf (show 1 ∈ Icc (f 0) (f R) by
    exact ⟨by simp [f], low⟩)
  refine ⟨t • y, ?_⟩
  rw [radial, smul_smul, show w (‖t • y‖ ^ 2) * t = 1 from ht, one_smul]

theorem proper : IsProperMap (radial w) := by
  refine isProperMap_iff_tendsto_cocompact.mpr ⟨h.smooth_radial.continuous, ?_⟩
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  apply Filter.tendsto_atTop.2
  intro b
  have h1 := h.pos 1 one_pos
  filter_upwards [eventually_cobounded_le_norm (max 1 (b / w 1))] with x hx
  have lo : 1 ≤ ‖x‖ := (le_max_left _ _).trans hx
  have le : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ lo
  have hw := h.mono (mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (sq_nonneg ‖x‖) le
  rw [h.norm_radial]
  exact ((div_le_iff₀' h1).mp ((le_max_right _ _).trans hx)).trans
    (mul_le_mul_of_nonneg_right hw (norm_nonneg _))

noncomputable def homeo (h : Profile w) : Model ≃ₜ Model :=
  (Equiv.ofBijective (radial w) ⟨h.inj, h.onto⟩).toHomeomorphOfContinuousClosed
    h.smooth_radial.continuous h.proper.isClosedMap

end Profile

end Poincare.Singular

namespace Poincare.Singular
open Set Real Topology
open scoped ContDiff RealInnerProductSpace
open Straighten

/-- Replace the squared radius by a positive constant on a smaller ball.
Between the two radii, vary the coefficient monotonically. -/
noncomputable def liftRadius (η s : ℝ) :=
  η + (s - η) * smoothTransition (s / η - 1)

variable {η : ℝ}

theorem lift_smooth (η : ℝ) : ContDiff ℝ ∞ (liftRadius η) :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (smoothTransition.contDiff.comp ((contDiff_id.div_const η).sub contDiff_const)))

theorem lift_low (he : 0 < η) {s : ℝ} (hs : s ≤ η) : liftRadius η s = η := by
  rw [liftRadius, smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one he).mpr hs)),
    mul_zero, add_zero]

theorem lift_high (he : 0 < η) {s : ℝ} (hs : 2 * η ≤ s) : liftRadius η s = s := by
  have ht : 2 ≤ s / η := (le_div_iff₀ he).mpr hs
  rw [liftRadius, smoothTransition.one_of_one_le (by linarith), mul_one, add_sub_cancel]

theorem lift_mono (he : 0 < η) : Monotone (liftRadius η) := by
  intro s t h
  by_cases ht : t ≤ η
  · rw [lift_low he (h.trans ht), lift_low he ht]
  have hn : 0 ≤ t - η := sub_nonneg.mpr (le_of_not_ge ht)
  by_cases hs : s ≤ η
  · rw [lift_low he hs, liftRadius]
    exact le_add_of_nonneg_right (mul_nonneg hn (smoothTransition.nonneg _))
  unfold liftRadius
  exact add_le_add_right (mul_le_mul (sub_le_sub_right h η)
    (smoothTransition.monotone (sub_le_sub_right (div_le_div_of_nonneg_right h he.le) 1))
    (smoothTransition.nonneg _) hn) _

namespace Profile
variable {w : ℝ → ℝ} (h : Profile w)
include h

theorem lifted (he : 0 < η) : Profile (w ∘ liftRadius η) := by
  have hp : ∀ s, 0 < liftRadius η s := by
    intro s
    have le := lift_mono he (min_le_right η s)
    rw [lift_low he (min_le_left _ _)] at le
    exact he.trans_le le
  exact ⟨h.smooth.comp (lift_smooth η),
    fun x _ y _ hxy ↦ h.mono (hp x).le (hp y).le (lift_mono he hxy),
    (h.pos _ (hp 0)).le, fun x _ ↦ h.pos _ (hp x)⟩

theorem deriv_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ deriv w s := by
  have hd := h.smooth.differentiable (by simp) s
  rw [← hd.derivWithin (uniqueDiffOn_Ici 0 s hs)]
  exact h.mono.derivWithin_nonneg

theorem derivative (x v : Model) :
    fderiv ℝ (radial w) x v =
      w (‖x‖ ^ 2) • v + (deriv w (‖x‖ ^ 2) * (2 * ⟪x, v⟫)) • x := by
  let l : ℝ → Model := fun t ↦ x + t • v
  have hl : HasDerivAt l v 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  have hz : l 0 = x := by simp [l]
  have hw := (h.smooth.differentiable (by simp) (‖l 0‖ ^ 2)).hasDerivAt
  have ds := hl.norm_sq
  have dc := hw.comp_of_eq 0 ds rfl
  have dw := dc.smul hl
  have dg := (h.smooth_radial.differentiable (by simp) x).hasFDerivAt
  have dl := dg.comp_hasDerivAt_of_eq 0 hl hz.symm
  have hh : HasDerivAt (radial w ∘ l)
      (w (‖l 0‖ ^ 2) • v + (deriv w (‖l 0‖ ^ 2) * (2 * ⟪l 0, v⟫)) • l 0) 0 := dw
  rw [hz] at hh
  exact dl.unique hh

/-- The derivative is positive definite wherever the weight is positive. -/
theorem regular (x : Model) (hp : 0 < w (‖x‖ ^ 2)) : Regular (radial w) x := by
  refine ⟨h.smooth_radial.contDiffAt, ?_⟩
  intro u z huz
  by_contra ne
  let v := u - z
  have hv : v ≠ 0 := sub_ne_zero.mpr ne
  have zero : fderiv ℝ (radial w) x v = 0 := by
    rw [show v = u - z from rfl, map_sub, huz, sub_self]
  rw [h.derivative] at zero
  have he := congrArg (fun y : Model ↦ ⟪y, v⟫) zero
  simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, inner_zero_left] at he
  have hn := mul_nonneg (h.deriv_nonneg (sq_nonneg ‖x‖)) (sq_nonneg ⟪x, v⟫)
  have pos := mul_pos hp (pow_pos (norm_pos_iff.mpr hv) 2)
  nlinarith

theorem critical (hz : w 0 = 0) : fderiv ℝ (radial w) 0 = 0 := by
  ext1 v
  simp [h.derivative, hz]

theorem regular_lift (he : 0 < η) (x : Model) : Regular (radial (w ∘ liftRadius η)) x := by
  apply (h.lifted he).regular x
  have le := lift_mono he (sq_nonneg ‖x‖)
  rw [lift_low he he.le] at le
  exact h.pos _ (he.trans_le le)

end Profile
end Poincare.Singular
