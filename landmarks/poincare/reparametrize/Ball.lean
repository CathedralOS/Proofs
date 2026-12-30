import Sign

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

noncomputable local instance cellModel (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

noncomputable local instance cell3 : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

local instance smoothCell3 : IsManifold (𝓡∂ 3) ∞ (ClosedCell 3) :=
  Handle.closedCellIsManifold 2

variable (d : Change)

theorem inward {x : Space} (h : ‖x‖ ≤ 1) : ‖d.φ x‖ ≤ 1 := by
  apply mem_closedBall_zero_iff.mp
  rw [← d.ball]
  exact ⟨x, mem_closedBall_zero_iff.mpr h, rfl⟩

theorem backward_inward {x : Space} (h : ‖x‖ ≤ 1) : ‖d.φ.symm x‖ ≤ 1 := by
  have hit := mem_closedBall_zero_iff.mpr h
  rw [← d.ball] at hit
  obtain ⟨y, hy, rfl⟩ := hit
  rw [d.φ.symm_apply_apply]
  exact mem_closedBall_zero_iff.mp hy

theorem smooth_restriction (f : Space → Space) (hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f)
    (h : ∀ x : ClosedCell 3, ‖f x.val‖ ≤ 1) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (fun x : ClosedCell 3 => (⟨f x.val, h x⟩ : ClosedCell 3)) := by
  have em := Manifold.isSmoothEmbedding_closedCell_inclusion 2
  have hc := hf.comp em.contMDiff
  intro x
  rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
    (em.isImmersion.isImmersionAt _)]
  exact ⟨(hc.continuous.subtype_mk h).continuousAt, hc x⟩

noncomputable def restrict : ClosedCell 3 ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ ClosedCell 3 where
  toFun x := ⟨d.φ x.val, inward d x.property⟩
  invFun x := ⟨d.φ.symm x.val, backward_inward d x.property⟩
  left_inv _ := Subtype.ext (d.φ.symm_apply_apply _)
  right_inv _ := Subtype.ext (d.φ.apply_symm_apply _)
  contMDiff_toFun := smooth_restriction _ d.φ.contMDiff (fun x => inward d x.property)
  contMDiff_invFun :=
    smooth_restriction _ d.φ.symm.contMDiff (fun x => backward_inward d x.property)

theorem fixed (p : Neck.S2) : restrict d (sphereToClosedCell p) = sphereToClosedCell p :=
  Subtype.ext (d.fixed p.property)

theorem interior (x : ClosedCell 3) (hx : (𝓡∂ 3).IsInteriorPoint x) :
    (𝓡∂ 3).IsInteriorPoint (restrict d x) :=
  (((restrict d).isLocalDiffeomorph x).isInteriorPoint_iff (by simp)).mp hx

end Poincare.Reparametrize
