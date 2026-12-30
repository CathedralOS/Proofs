import WidthObservation
import ConeRecognition
import Shell

namespace Poincare.Width
open DifferentialGeometry.Topology.PiecewiseLinear
universe u

theorem smooth (histories : Histories.{u}) (extension : Binary.Shell) : Smooth.{u} :=
  Isotopy.smooth (Binary.binary extension) (controlled histories)

theorem topological (histories : Histories.{u}) (atlas : Smoothing.{u}) : Topological.{u} :=
  PatchRecognition.topological (controlled histories) atlas

theorem target (histories : Histories.{0}) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  from_topological (topological histories
    (smoothing_of_PL (plApproximation_of_plApproximationManifold approximation) model))

/-- info: 'Poincare.Width.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth

/-- info: 'Poincare.Width.topological' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms topological

/-- info: 'Poincare.Width.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

open Lean in
run_cmd do
  for (src, dst) in [
      (``target, ``topological), (``target, ``from_topological),
      (``smooth, ``Isotopy.smooth), (``smooth, ``Binary.binary), (``smooth, ``controlled),
      (``topological, ``PatchRecognition.topological), (``topological, ``controlled),
      (``propagate, ``Transported.event_bound)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

open Lean in
run_cmd do
  let modules := [`WidthObservation, `WidthControl, `WidthBarrier, `EventTimes, `ReceiveEvents,
    `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
    `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
    `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport, `Normalize]
  Replay.paths ``smooth (`Shell :: modules)
  let patch := [`ConeRecognition, `ConePatch, `ConePlacement, `ConeTransition,
    `AlexanderCone, `ReceiveRays] ++ modules
  Replay.paths ``topological patch
  Replay.paths ``target patch

end Poincare.Width
