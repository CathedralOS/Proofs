import Radial

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

noncomputable def probe (p : Neck.S2) (v : Speed) (t : ℝ) : CollarDomain :=
  (p, ⟨max (-(1/4)) (min (1/4) (v.val * t)), by
    constructor
    · exact lt_of_lt_of_le (by norm_num : -(1/2 : ℝ) < -(1/4)) (le_max_left _ _)
    exact max_lt (by norm_num) (lt_of_le_of_lt (min_le_left _ _) (by norm_num))⟩)

theorem start_probe (p : Neck.S2) (v : Speed) :
    probe p v 0 = (p, Radial.zero) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  norm_num [probe, Radial.zero, min_def, max_def]

theorem speed_probe (p : Neck.S2) (v : Speed) :
    ∀ᶠ t in 𝓝 (0 : ℝ), (probe p v t).2.val = v.val * t := by
  have h : ContinuousAt (fun t : ℝ => v.val * t) 0 := by fun_prop
  have l : ∀ᶠ t in 𝓝 (0 : ℝ), -(1/4) < v.val * t :=
    h (lt_mem_nhds (show -(1/4) < v.val * 0 by norm_num))
  have r : ∀ᶠ t in 𝓝 (0 : ℝ), v.val * t < 1/4 :=
    h (gt_mem_nhds (show v.val * 0 < 1/4 by norm_num))
  filter_upwards [l, r] with t lt gt
  simp only [probe, min_eq_right gt.le, max_eq_right lt.le]

theorem smooth_probe (p : Neck.S2) (v : Speed) :
    ContMDiffAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) ∞ (probe p v) 0 := by
  have h : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (probe p v t).2) 0 := by
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
      ((Manifold.IsImmersion.of_opens (I := 𝓘(ℝ)) (n := ∞) collarInterval).isImmersionAt _)]
    have val : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => v.val * t) 0 :=
      (contMDiff_const.mul contMDiff_id) _
    have hc : Continuous (fun t => (probe p v t).2.val) := by unfold probe; dsimp; fun_prop
    exact ⟨(hc.subtype_mk _).continuousAt, val.congr_of_eventuallyEq (speed_probe p v)⟩
  exact contMDiffAt_const.prodMk h

end Poincare.Germ
