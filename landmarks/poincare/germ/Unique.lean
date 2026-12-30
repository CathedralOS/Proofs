import Bicollar
import Probe

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)
variable (w : Speed) (p : Neck.S2)

-- Probe both charts along the same old tube ray at speed v*w.
theorem exchange (t : ℝ) (pos : 0 ≤ t)
    (hv : (probe p v t).2.val = v.val * t)
    (hw : (probe p w t).2.val = w.val * t) :
    paste E a s v (probe p w t) = paste E a s w (probe p v t) := by
  have lv : 0 ≤ (probe p v t).2.val := hv.symm ▸ mul_nonneg v.property.1.le pos
  have lw : 0 ≤ (probe p w t).2.val := hw.symm ▸ mul_nonneg w.property.1.le pos
  rw [at_core E a s v _ lw, at_core E a s w _ lv]
  apply congrArg E.capping.coreInclusion
  apply Subtype.ext
  rw [on_core E a s v _ lw, on_core E a s w _ lv]
  apply congrArg (E.tubes.tube a)
  refine Prod.ext rfl (Subtype.ext ?_)
  simp only [tube, Radial.height, hv, hw, mul_left_comm v.val w.val]

theorem unique_at (seam : SmoothSeam E a s w)
    (candidate : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (paste E a s v) (p, Radial.zero)) :
    v = w := by
  obtain ⟨i, hi, eq⟩ := seam_local E a s w seam p
  let γ := paste E a s v ∘ probe p w
  have first : γ 0 = i (p, Radial.zero) := by
    change paste E a s v (probe p w 0) = _
    rw [start_probe, ← eq hi, at_cap E a s v _ le_rfl, at_cap E a s w _ le_rfl]
  have curve : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ 0 := by
    apply ContMDiffAt.comp 0 _ (smooth_probe p w)
    rw [start_probe]
    exact candidate
  have back : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ)) ∞ i.symm (γ 0) := by
    rw [first]
    exact i.symm.contMDiffOn_toFun.contMDiffAt
      (i.symm.open_source.mem_nhds (i.toPartialEquiv.map_source hi))
  let f := fun t => (i.symm (γ t)).2.val
  have sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ f 0 := by
    have time : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ (fun q : CollarDomain => q.2.val) :=
      contMDiff_subtype_val.comp contMDiff_snd
    exact (time _).comp 0 (back.comp 0 curve)
  have hit (u : Speed) : ∀ᶠ t in 𝓝 (0 : ℝ), probe p u t ∈ i.source :=
    (smooth_probe p u).continuousAt (i.open_source.mem_nhds ((start_probe p u).symm ▸ hi))
  have near : ∀ᶠ t in 𝓝 (0 : ℝ), (probe p v t).2.val = v.val * t ∧
      (probe p w t).2.val = w.val * t ∧ probe p v t ∈ i.source ∧ probe p w t ∈ i.source :=
    (speed_probe p v).and ((speed_probe p w).and ((hit v).and (hit w)))
  refine Subtype.ext (slopes f v.val w.val
    ((contMDiffAt_iff_contDiffAt.mp sm).differentiableAt (by simp)) ?_ ?_)
  · filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
    obtain ⟨hv, hw, hv', _⟩ := h
    change (i.symm (paste E a s v (probe p w t))).2.val = _
    rw [exchange E a s v w p t ht hv hw, eq hv',
      show i.symm (i (probe p v t)) = probe p v t from i.toPartialEquiv.left_inv hv', hv]
  filter_upwards [near.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t h ht
  obtain ⟨_, hw, _, hw'⟩ := h
  have low : (probe p w t).2.val ≤ 0 := hw.symm ▸ mul_nonpos_of_nonneg_of_nonpos w.property.1.le ht
  change (i.symm (paste E a s v (probe p w t))).2.val = _
  rw [at_cap E a s v _ low, ← at_cap E a s w _ low, eq hw',
    show i.symm (i (probe p w t)) = probe p w t from i.toPartialEquiv.left_inv hw', hw]

/-- info: 'Poincare.Germ.unique_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unique_at

end Poincare.Germ
