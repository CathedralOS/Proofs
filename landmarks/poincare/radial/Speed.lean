import Flanks

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

noncomputable abbrev Speed := Ioc (0 : ℝ) (4 / 3)

noncomputable def blend (r : ℝ) := Real.smoothTransition (4 * r - 2)

theorem smooth_blend : ContDiff ℝ ∞ blend :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem rises : Monotone blend :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

variable (v : Speed)

noncomputable def gain := 1 - 3 * v.val / 4

theorem gain_range : gain v ∈ Ico (0 : ℝ) 1 := by
  unfold gain
  constructor <;> linarith [v.property.1, v.property.2]

noncomputable def adjust (r : ℝ) := r + (1 - r) * (gain v * blend r)

theorem smooth : ContDiff ℝ ∞ (adjust v) :=
  contDiff_id.add ((contDiff_const.sub contDiff_id).mul (contDiff_const.mul smooth_blend))

theorem center (r : ℝ) (h : r ≤ 1 / 2) : adjust v r = r := by
  unfold adjust blend
  rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem end_formula (r : ℝ) (h : 3 / 4 ≤ r) :
    adjust v r = 1 + 3 * v.val / 4 * (r - 1) := by
  unfold adjust gain blend
  rw [Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem speed_at_port :
    HasDerivAt (fun r => (4 * adjust v r - 1) / 3) v.val 1 := by
  have h : HasDerivAt (fun t : ℝ => 1 + v.val * (t - 1)) v.val 1 := by
    simpa only [mul_one] using (((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul v.val).const_add 1
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (show (3:ℝ)/4 < 1 by norm_num)] with r hr
  rw [end_formula v r (le_of_lt hr)]
  ring

theorem increasing (r : ℝ) : 0 < deriv (adjust v) r := by
  by_cases h : r ≤ 1
  · have hb := (smooth_blend.differentiable (by simp) r).hasDerivAt
    have hd := (hasDerivAt_id' r).fun_add
      (((hasDerivAt_id' r).const_sub 1).fun_mul (hb.const_mul (gain v)))
    have a : gain v * blend r ≤ gain v :=
      mul_le_of_le_one_right (gain_range v).1 (Real.smoothTransition.le_one _)
    have b := mul_nonneg (sub_nonneg.mpr h)
      (mul_nonneg (gain_range v).1 (rises.deriv_nonneg (x := r)))
    unfold adjust
    rw [hd.deriv]
    linarith [(gain_range v).2]
  have d : HasDerivAt (adjust v) (3 * v.val / 4) r := by
    have k : HasDerivAt (fun t : ℝ => 1 + 3 * v.val / 4 * (t - 1)) (3 * v.val / 4) r := by
      simpa only [mul_one] using
        (((hasDerivAt_id' r).sub_const 1).const_mul (3 * v.val / 4)).const_add 1
    apply k.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds (show (3:ℝ)/4 < r by linarith)] with x hx
    exact end_formula v x (le_of_lt hx)
  rw [d.deriv]
  linarith [v.property.1]

end Poincare.Radial
