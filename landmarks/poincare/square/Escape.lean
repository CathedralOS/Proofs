import Boxes
import Fields

section
open Set Metric
open scoped ContDiff

-- One excursion for each seed suffices. Neither eventual escape from every
-- compact set nor a continuous choice of the escape time is required.
def Poincare.Escape : Prop :=
  ∀ (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ}, ContDiff ℝ ∞ v → (∀ z, v z ≠ 0) →
    (∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t) →
    (∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1) →
    ∀ z : ℂ, z.re ∈ Ico 0 1 → z.im ∈ Ioo 0 1 → ∃ t ≥ 0, φ t z ∉ closedBall (0 : ℂ) 2

namespace Poincare

-- On a compact disk a positive horizontal component has a uniform lower bound.
theorem forward_exit (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ} (hv : Continuous v)
    (hd : ∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t)
    (positive : ∀ w ∈ closedBall (0 : ℂ) 2, 0 < (v w).re)
    (z : ℂ) (hz : 0 ≤ z.re) : ∃ t ≥ 0, φ t z ∉ closedBall (0 : ℂ) 2 := by
  by_contra! trapped
  obtain ⟨w, hw, minimum⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_isMinOn
    ⟨_, trapped 0 le_rfl⟩ (Complex.continuous_re.comp hv).continuousOn
  have hwpos := positive w hw
  let T := 3 / (v w).re
  have hT : 0 < T := div_pos (by norm_num) hwpos
  have h (t : ℝ) : HasDerivAt (fun s ↦ (φ s z).re) (v (φ t z)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd z t)
  obtain ⟨s, hs, heq⟩ := exists_hasDerivAt_eq_slope
    (fun t ↦ (φ t z).re) (fun t ↦ (v (φ t z)).re) hT
    (fun t _ ↦ (h t).continuousAt.continuousWithinAt) (fun t _ ↦ h t)
  rw [φ.map_zero_apply, sub_zero, eq_div_iff hT.ne'] at heq
  have lower : (v w).re ≤ (v (φ s z)).re := minimum (trapped s hs.1.le)
  have upper : (φ T z).re ≤ 2 :=
    (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
      (by simpa only [mem_closedBall, dist_zero_right] using trapped T hT.le))
  have bound := mul_le_mul_of_nonneg_right lower hT.le
  rw [heq, show (v w).re * T = 3 from mul_div_cancel₀ _ hwpos.ne'] at bound
  linarith

def VerticalEscape : Prop :=
  ∀ (φ : _root_.Flow ℝ ℂ) {v : ℂ → ℂ}, ContDiff ℝ ∞ v → (∀ z, v z ≠ 0) →
    (∀ z t, HasDerivAt (fun s ↦ φ s z) (v (φ t z)) t) →
    (∀ z : ℂ, z.re ≤ 0 ∨ 1 ≤ z.re ∨ z.im ≤ 0 ∨ 1 ≤ z.im → v z = 1) →
    (∃ w : ℂ, w.re ∈ Ioo 0 1 ∧ w.im ∈ Ioo 0 1 ∧ (v w).re = 0) →
    ∀ z : ℂ, z.re ∈ Ico 0 1 → z.im ∈ Ioo 0 1 → ∃ t ≥ 0, φ t z ∉ closedBall (0 : ℂ) 2

theorem escape_of_vertical (remaining : VerticalEscape) : Escape := by
  intro φ v hv hnz hd fixed z hr hi
  by_cases positive : ∀ w ∈ closedBall (0 : ℂ) 2, 0 < (v w).re
  · exact forward_exit φ hv.continuous hd positive z hr.1
  push Not at positive
  obtain ⟨x, _, hx⟩ := positive
  have zero : v 0 = 1 := fixed 0 (Or.inl (by simp))
  obtain ⟨w, hw⟩ := intermediate_value_univ x 0 (Complex.continuous_re.comp hv.continuous)
    (show (0 : ℝ) ∈ Icc (v x).re (v 0).re from ⟨hx, by simp [zero]⟩)
  change (v w).re = 0 at hw
  have inside : ¬ (w.re ≤ 0 ∨ 1 ≤ w.re ∨ w.im ≤ 0 ∨ 1 ≤ w.im) := by
    intro outside
    rw [fixed w outside, Complex.one_re] at hw
    exact one_ne_zero hw
  push Not at inside
  exact remaining φ hv hnz hd fixed
    ⟨w, ⟨inside.1, inside.2.1⟩, inside.2.2, hw⟩ z hr hi

/-- info: 'Poincare.escape_of_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms escape_of_vertical

end Poincare
end
