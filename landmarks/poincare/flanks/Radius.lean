import Chart

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

noncomputable def ringDomain : TopologicalSpace.Opens Model :=
  ⟨norm ⁻¹' Ioo ((1 : ℝ) / 4) 1, isOpen_Ioo.preimage continuous_norm⟩

theorem bounds (p : ringDomain) : 1 / 4 < ‖p.val‖ ∧ ‖p.val‖ < 1 := p.property

theorem away (p : ringDomain) : p.val ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [(bounds p).1])

noncomputable def polar (p : ringDomain) : Shell :=
  (unitVecFun p.val, ⟨‖p.val‖, (bounds p).1.le, (bounds p).2.le⟩)

theorem recover (p : ringDomain) : (ray (polar p)).val = p.val := by
  change ‖p.val‖ • (unitVecFun p.val).val = p.val
  rw [unitVecFun_of_ne (away p)]
  exact smul_unitVec _ _

theorem covers (z : Shell) (lo : z.2 ≠ Interiors.inner) (hi : z.2 ≠ Interiors.outer) :
    ∃ p : ringDomain, polar p = z := by
  have h : (ray z).val ∈ ringDomain := by
    change ‖(ray z).val‖ ∈ Ioo _ _
    rw [ray_norm]
    exact ⟨lt_of_le_of_ne z.2.property.1 (fun e => lo (Subtype.ext e.symm)),
      lt_of_le_of_ne z.2.property.2 (fun e => hi (Subtype.ext e))⟩
  exact ⟨⟨_, h⟩, ray_injective (Subtype.ext (recover ⟨_, h⟩))⟩

theorem smooth_direction :
    ContMDiff (𝓡 3) (𝓡 2) ∞ (fun p : ringDomain => (polar p).1) := by
  intro p
  exact (contMDiffAt_subtype_iff (U := ringDomain) (f := unitVecFun) (x := p)).mpr
    (contMDiffAt_unitVecFun_self p.val (away p))

theorem smooth_norm :
    ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : ringDomain => ‖p.val‖) := by
  intro p
  exact (contMDiffAt_subtype_iff (U := ringDomain) (f := norm) (x := p)).mpr
    (contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.norm ℝ (away p)))

end Poincare.Flanks
