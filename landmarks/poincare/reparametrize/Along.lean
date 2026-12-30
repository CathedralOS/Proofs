import Glue

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- The input and output manifolds, the capped manifold, and the tubes
-- are unchanged. The run and the marked charts use the corrected caps.
def ReadyToGlue (F : SphericalCutCapTransition M Q) : Prop :=
  ∀ a : F.tubes.Index, Trivial (M.component (middle F a)).Carrier →
    Run F (start F a) (localTubes F a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move F) (start F a) y →
      Ready F y ∧ ∃ hy : Good F y, ∀ e (leaf : Active F y e),
        Prepared F y e hy leaf ∧ Solved F y e hy leaf Radial.unit Radial.unit

theorem along (extend : Extension)
    (charts : ∀ a : E.tubes.Index, ∀ s : Bool, Nonempty (Charts E a s)) :
    ∃ choices : E.tubes.Boundary → Change,
      (Extinction.Step (replace E choices) ↔ Extinction.Step E) ∧
      ReadyToGlue (replace E choices) := by
  obtain ⟨d, seams⟩ := corrected E extend charts
  refine ⟨d, step E d, ?_⟩
  intro a h
  obtain ⟨run, all⟩ := Germ.along (replace E d) a h
  refine ⟨run, ?_⟩
  intro y path
  obtain ⟨ready, hy, steps⟩ := all y path
  refine ⟨ready, hy, ?_⟩
  intro e leaf
  obtain ⟨prepared, solve⟩ := steps e leaf
  exact ⟨prepared, solve Radial.unit Radial.unit (seams (e.1, e.2)) (seams (e.1, !e.2))⟩

/-- info: 'Poincare.Reparametrize.replace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replace

/-- info: 'Poincare.Reparametrize.corrected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms corrected

/-- info: 'Poincare.Reparametrize.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Germ, `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches,
  `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Reparametrize
