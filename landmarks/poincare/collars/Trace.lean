import Cap

namespace Poincare.Collars
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Reparametrize Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem corrected (extend : Extension) :
    ∃ d : E.tubes.Boundary → Change, ∀ b : E.tubes.Boundary,
      SmoothSeam (replace E d) b.1 b.2 Radial.unit :=
  Reparametrize.corrected E extend (charts E)

theorem along (extend : Extension) :
    ∃ d : E.tubes.Boundary → Change,
      (Extinction.Step (replace E d) ↔ Extinction.Step E) ∧ ReadyToGlue (replace E d) :=
  Reparametrize.along E extend (charts E)

theorem from_isotopy (isotopy : SphereIsotopy) :
    ∃ d : E.tubes.Boundary → Change,
      (Extinction.Step (replace E d) ↔ Extinction.Step E) ∧ ReadyToGlue (replace E d) :=
  along E (extension_of_isotopy isotopy)

/-- info: 'Poincare.Collars.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corrected

/-- info: 'Poincare.Collars.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

/-- info: 'Poincare.Collars.from_isotopy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_isotopy

run_cmd Replay.paths ``along [`Reparametrize, `Transition, `Germ, `Radial, `Flanks, `Cylinder,
  `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Collars
