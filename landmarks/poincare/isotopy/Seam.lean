import GermIsotopy

namespace Poincare.Isotopy
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors
open Cylinder Flanks Radial Germ Reparametrize ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

theorem sphere : SphereIsotopy := by
  intro F c r hr source fixed outside O openO inside
  exact F.exists_contDiff_compact_isotopy_eqOn_sphere_neighborhood_of_mapsTo_compl_ball
    hr source fixed outside openO inside

theorem extend : Extension := extension_of_isotopy sphere

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem corrected :
    ∃ d : E.tubes.Boundary → Change, ∀ b : E.tubes.Boundary,
      SmoothSeam (replace E d) b.1 b.2 Radial.unit :=
  Collars.corrected E extend

theorem along :
    ∃ d : E.tubes.Boundary → Change,
      (Extinction.Step (replace E d) ↔ Extinction.Step E) ∧ ReadyToGlue (replace E d) :=
  Collars.along E extend

/-- info: 'Poincare.Isotopy.sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sphere

/-- info: 'Poincare.Isotopy.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms extend

/-- info: 'Poincare.Isotopy.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corrected

/-- info: 'Poincare.Isotopy.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
  `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Isotopy
