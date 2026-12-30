import Core
import CollarSource.Topology.Manifold.ClosedBall.Collar

namespace Poincare.Collars
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Reparametrize Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

attribute [local instance] Reparametrize.cellModel Reparametrize.cell3 Reparametrize.smoothCell3

theorem cap_chart :
    ∃ B : Chart E, Metric.sphere 0 1 ⊆ B.source ∧
      ∀ x : ClosedCell 3, x.val ∈ B.source → B x.val = E.capping.cap (a, s) x := by
  obtain ⟨d, _, eq⟩ := Manifold.exists_smoothTwoSidedCollar_of_closedCell_embedding
    (m := 2) (E.capping.cap (a, s)) (E.capping.cap_embedding (a, s))
  let v := Classical.arbitrary Neck.S2
  refine ⟨d.radialPartialDiffeomorph v, d.sphere_subset_radialPartialDiffeomorph_source v, ?_⟩
  intro x hx
  obtain ⟨hne, ht⟩ := (d.mem_radialPartialDiffeomorph_source_iff v x.val).mp hx
  let z := Manifold.sphereDirection v x.val
  have origin := d.radialPartialDiffeomorph_apply v z ‖x.val‖ (norm_pos_iff.mpr hne) ht
  rw [Manifold.norm_smul_sphereDirection v hne] at origin
  refine origin.trans ((eq (z, ⟨1 - ‖x.val‖, ht⟩) (sub_nonneg.mpr x.property)).trans ?_)
  apply congrArg (E.capping.cap (a, s))
  apply Subtype.ext
  change (1 - (1 - ‖x.val‖)) • (Manifold.sphereDirection v x.val : Space) = x.val
  rw [sub_sub_cancel, Manifold.norm_smul_sphereDirection v hne]

theorem charts : Nonempty (Charts E a s) := by
  obtain ⟨K, shell, rimK, core⟩ := core_chart E a s
  obtain ⟨B, rimB, cap⟩ := cap_chart E a s
  exact ⟨⟨K, B, shell, rimK, rimB, core, cap⟩⟩

/-- info: 'Poincare.Collars.charts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms charts

end Poincare.Collars
