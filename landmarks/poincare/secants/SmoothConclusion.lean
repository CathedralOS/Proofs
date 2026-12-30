import FamilyEndpoints
import Resolved

namespace Poincare
universe u

theorem smooth_of_extinction (h : Isotopy.Controlled.{u}) : Smooth.{u} :=
  Isotopy.smooth (Binary.binary (shell_of_planar planar)) h

theorem smooth_of_families (h : Width.Minmax.Supply.{u}) : Smooth.{u} :=
  Width.Minmax.smooth planar h

/-- info: 'Poincare.smooth_of_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth_of_extinction

/-- info: 'Poincare.smooth_of_families' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth_of_families

open Lean in
run_cmd do
  for (src, dst) in [
      (``smooth_of_extinction, ``planar), (``smooth_of_extinction, ``shell_of_planar),
      (``smooth_of_extinction, ``Binary.binary), (``smooth_of_extinction, ``Isotopy.smooth),
      (``smooth_of_families, ``planar), (``smooth_of_families, ``Width.Minmax.smooth)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
  let common := [`Resolved, `Evacuation, `FlowBox, `Chord, `Periodic, `Secants, `ReceiveMean,
    `Square, `Core, `Crossing, `Boxes, `Fields, `Extension, `Charts, `Product, `Binary, `Shell,
    `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial,
    `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
    `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport, `Normalize]
  Replay.paths ``smooth_of_extinction common
  Replay.paths ``smooth_of_families (common ++ [`FamilyEndpoints, `ScalarEndpoints,
    `ScalarDerivatives, `Minmax, `Ramps, `ReceiveMinmax, `HalfScalarContinuity, `AffineVariation,
    `MetricInput, `WidthEvolution, `ScalarPropagation, `ScalarReaction, `Minimum, `ReceiveMinimum,
    `WidthEndpoints, `WidthObservation, `WidthControl, `WidthBarrier, `EventTimes, `ReceiveEvents])

end Poincare
