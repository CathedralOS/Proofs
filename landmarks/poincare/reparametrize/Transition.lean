import Cap

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

attribute [local instance] cellModel cell3 smoothCell3
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (changes : E.tubes.Boundary → Change)

noncomputable def capping : SphericalCapping M E.capped E.tubes where
  coreCharts := E.capping.coreCharts
  coreSmooth := E.capping.coreSmooth
  core_induced := E.capping.core_induced
  core_compact := E.capping.core_compact
  core_boundary := E.capping.core_boundary
  coreInclusion := E.capping.coreInclusion
  core_embedding := E.capping.core_embedding
  cap := cap E changes
  cap_embedding b := (E.capping.cap_embedding b).comp_diffeomorph (restrict (changes b))
  attaching := E.capping.attaching
  boundary_eq b p := by
    change E.capping.cap b (restrict (changes b) (sphereToClosedCell p)) = _
    rw [fixed, E.capping.boundary_eq]
  exhaustive := by
    simp only [range_cap]
    exact E.capping.exhaustive
  core_cap_intersection b := by
    rw [range_cap]
    exact E.capping.core_cap_intersection b
  cap_disjoint := by
    intro b c ne
    rw [range_cap, range_cap]
    exact E.capping.cap_disjoint ne
  core_positive := E.capping.core_positive
  cap_positive := cap_positive E changes
  boundary_orientation_reversing := E.capping.boundary_orientation_reversing

-- All old points are still reached. In particular, the presentation
-- of the retained output has the same complement.
noncomputable def replace : SphericalCutCapTransition M Q where
  source_nonempty := E.source_nonempty
  tubes := E.tubes
  capped := E.capped
  capping := capping E changes
  discarded := E.discarded
  presentation := E.presentation
  presentation_positive := E.presentation_positive
  every_component_meets_core := E.every_component_meets_core
  retained_complement := by
    refine E.retained_complement.trans ?_
    ext q
    constructor
    · rintro ⟨b, z, eq⟩
      obtain ⟨y, rfl⟩ := (restrict (changes b)).surjective z
      exact ⟨b, y, eq⟩
    rintro ⟨b, z, eq⟩
    exact ⟨b, restrict (changes b) z, eq⟩
  nontrivial := E.nontrivial

theorem step : Extinction.Step (replace E changes) ↔ Extinction.Step E := Iff.rfl

end Poincare.Reparametrize
