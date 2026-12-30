import SmoothCharts
import SmoothConclusion

namespace Poincare.Straighten

theorem target_of_extinction (h : Isotopy.Controlled.{0}) (localSmooth : Local) :
    Problem.Target :=
  from_smooth (smoothing localSmooth) (smooth_of_extinction h)

theorem target (h : Width.Minmax.Supply.{0}) (localSmooth : Local) :
    Problem.Target :=
  from_smooth (smoothing localSmooth) (smooth_of_families h)

/-- info: 'Poincare.Straighten.target_of_extinction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target_of_extinction

/-- info: 'Poincare.Straighten.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

open Lean in
run_cmd do
  for (src, dst) in [
      (``target_of_extinction, ``from_smooth), (``target_of_extinction, ``smoothing),
      (``target_of_extinction, ``smooth_of_extinction), (``target, ``from_smooth),
      (``target, ``smoothing), (``target, ``smooth_of_families)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"
  let common := [`SmoothCharts, `CompactCharts, `Differential, `AtlasStraightening, `SmoothConclusion,
    `Resolved, `Evacuation, `FlowBox, `Chord,
    `Periodic, `Secants, `ReceiveMean, `Square, `Core, `Crossing, `Boxes, `Fields, `Extension,
    `Charts, `Product, `Binary, `Shell, `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition,
    `Germ, `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap,
    `Bridge, `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport, `Normalize]
  Replay.paths ``target_of_extinction common
  Replay.paths ``target (common ++ [`FamilyEndpoints, `ScalarEndpoints, `ScalarDerivatives,
    `Minmax, `Ramps, `ReceiveMinmax, `HalfScalarContinuity, `AffineVariation, `MetricInput,
    `WidthEvolution, `ScalarPropagation, `ScalarReaction, `Minimum, `ReceiveMinimum,
    `WidthEndpoints, `WidthObservation, `WidthControl, `WidthBarrier, `EventTimes, `ReceiveEvents])

end Poincare.Straighten
