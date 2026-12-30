import Charts

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (c : Charts E a s)

theorem outer_core (x : Space) (hx : x ∈ c.K.source) (h : 1 ≤ ‖x‖) :
    c.K x ∈ range E.capping.coreInclusion := by
  obtain ⟨q, rfl⟩ := c.shell hx
  rw [norm_rad] at h
  exact ⟨_, (c.core q hx (by linarith)).symm⟩

attribute [local instance] cellModel cell3 smoothCell3

theorem cap_contact (x : ClosedCell 3)
    (hit : E.capping.cap (a, s) x ∈ range E.capping.coreInclusion) : ‖x.val‖ = 1 := by
  have h : E.capping.cap (a, s) x ∈
      range (E.capping.coreInclusion.comp (E.tubes.coreBoundarySphere (a, s))) := by
    rw [← E.capping.core_cap_intersection]
    exact ⟨hit, mem_range_self _⟩
  obtain ⟨p, e⟩ := h
  obtain ⟨w, rfl⟩ := (E.capping.attaching (a, s)).surjective p
  have eq : sphereToClosedCell w = x :=
    (E.capping.cap_embedding (a, s)).isEmbedding.injective
      ((E.capping.boundary_eq (a, s) w).trans e)
  rw [← eq]
  exact mem_sphere_zero_iff_norm.mp w.property

theorem inside_excluded (y : Space) (hy : y ∈ c.B.source)
    (hit : c.B y ∈ range E.capping.coreInclusion) : y ∈ (Metric.ball (0 : Space) 1)ᶜ := by
  intro bad
  have lt : ‖y‖ < 1 := mem_ball_zero_iff.mp bad
  let x : ClosedCell 3 := ⟨y, lt.le⟩
  have eq : c.B y = E.capping.cap (a, s) x := c.cap x hy
  exact lt.ne (cap_contact E a s x (eq ▸ hit))

theorem inverse_excluded (z : E.capped.Carrier) (hz : z ∈ c.B.target)
    (hit : z ∈ range E.capping.coreInclusion) :
    c.B.symm z ∈ (Metric.ball (0 : Space) 1)ᶜ := by
  have hy : c.B.symm z ∈ c.B.source := c.B.toPartialEquiv.map_target hz
  have he : c.B (c.B.symm z) = z := c.B.toPartialEquiv.right_inv hz
  exact inside_excluded E a s c _ hy (he.symm ▸ hit)

-- The transition cannot take an exterior point to the open ball.
theorem preserves_side :
    MapsTo (transition E a s c) ((Metric.ball 0 1)ᶜ ∩ (transition E a s c).source)
      (Metric.ball 0 1)ᶜ := by
  intro x h
  have hx : 1 ≤ ‖x‖ := not_lt.mp (fun lt => h.1 (mem_ball_zero_iff.mpr lt))
  have hit := outer_core E a s c x h.2.1 hx
  exact inverse_excluded E a s c (c.K x) h.2.2 hit

end Poincare.Reparametrize
