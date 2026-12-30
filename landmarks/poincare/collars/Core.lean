import Rank
import CollarSource.Topology.Manifold.HalfCollarExtension
import CollarSource.Topology.Manifold.SphereCollarCoordinates

namespace Poincare.Collars
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Reparametrize Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

attribute [local instance] Germ.length_pos sideModel sideSmooth
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

noncomputable abbrev Chart :=
  PartialDiffeomorph (𝓡 3) (𝓡 3) Space E.capped.Carrier ∞

-- Keep a band of width at most 1/4. Every point in the polar chart
-- lies in the domain of the old radial coordinates.
theorem in_shell {e : Neck.S2 → E.capped.Carrier} (d : SmoothTwoSidedCollar (𝓡 2) (𝓡 3) e)
    (v : Neck.S2) (width : d.radius ≤ 1 / 4) :
    (d.radialPartialDiffeomorph v).source ⊆ range rad := by
  intro x hx
  obtain ⟨hne, ht⟩ := (d.mem_radialPartialDiffeomorph_source_iff v x).mp hx
  let r : collarInterval := ⟨‖x‖ - 1, by
    constructor <;> linarith [ht.1, ht.2]⟩
  refine ⟨(Manifold.sphereDirection v x, r), ?_⟩
  change (1 + (‖x‖ - 1)) • (Manifold.sphereDirection v x : Space) = x
  rw [show 1 + (‖x‖ - 1) = ‖x‖ by ring, Manifold.norm_smul_sphereDirection v hne]

theorem core_chart :
    ∃ K : Chart E, K.source ⊆ range rad ∧ Metric.sphere 0 1 ⊆ K.source ∧
      ∀ q : CollarDomain, rad q ∈ K.source → 0 ≤ q.2.val →
        K (rad q) = E.capping.coreInclusion (Germ.liftCore E a s Radial.unit q) := by
  obtain ⟨d, width, eq⟩ := exists_smoothTwoSidedCollar_of_halfClosedInterval
    (J := 𝓡 2) (I := 𝓡 3) Germ.length_pos.out (outside E a s)
    (smooth_outside E a s) (outside_injective E a s)
    (fun z => outside_rank E a s (zeroPoint z))
  let v := Classical.arbitrary Neck.S2
  refine ⟨d.reverse.radialPartialDiffeomorph v,
    in_shell E d.reverse v width, d.reverse.sphere_subset_radialPartialDiffeomorph_source v, ?_⟩
  intro q h positive
  have ht := ((d.reverse.mem_radialPartialDiffeomorph_source_iff v (rad q)).mp h).2
  rw [norm_rad] at ht
  let p : Neck.S2 × symmetricOpenInterval d.radius := (q.1, ⟨1 - (1 + q.2.val), ht⟩)
  let r : Neck.S2 × symmetricOpenInterval d.radius := (p.1, d.reverseInterval p.2)
  have level : r.2.val = q.2.val := by
    change -(1 - (1 + q.2.val)) = q.2.val
    ring
  have pos : 0 ≤ r.2.val := level.symm ▸ positive
  let z : Strip := (r.1, ⟨r.2.val, pos, r.2.property.2.trans_le width⟩)
  have recover : Germ.includeHalf (includeStrip z) = q :=
    Prod.ext rfl (Subtype.ext level)
  have origin : d.reverse.radialPartialDiffeomorph v (rad q) = d.toFun r :=
    d.reverse.radialPartialDiffeomorph_apply v q.1 (1 + q.2.val) (by linarith) ht
  refine origin.trans ((eq r pos).trans ?_)
  change Germ.paste E a s Radial.unit (Germ.includeHalf (includeStrip z)) = _
  rw [recover, Germ.at_core E a s Radial.unit q positive]

end Poincare.Collars
