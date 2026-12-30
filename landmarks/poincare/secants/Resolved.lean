import Evacuation
import Square

namespace Poincare

open Filter Metric DifferentialGeometry.Topology.PiecewiseLinear

theorem escape : Escape := by
  intro φ v hv hn hd _ z _ _
  exact frequently_atTop.mp
    (Secants.eventually_outside φ hv hn hd (isCompact_closedBall (0 : ℂ) 2) z).frequently 0

theorem planar : Planar := planar_of_square (square_of_escape escape)

theorem from_secants (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target := from_escape escape traces approximation model

/-- info: 'Poincare.planar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms planar

/-- info: 'Poincare.from_secants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_secants

open Lean DifferentialGeometry.Analysis DifferentialGeometry.Topology.Flow Secants in
run_cmd do
  for (src, dst) in [
    (``from_secants, ``from_escape), (``from_secants, ``escape), (``escape, ``eventually_outside),
    (``eventually_outside, ``exists_smooth_planar_flowBox),
    (``eventually_outside, ``exists_transverse_hit_after),
    (``eventually_outside, ``no_recurrence), (``no_recurrence, ``hit),
    (``no_recurrence, ``exists_first_return_to_transverse_segment),
    (``hit, ``aperiodic), (``hit, ``Secants.lift), (``aperiodic, ``Secants.lift),
    (``hit, ``coincidence), (``aperiodic, ``coincidence),
    (``planar, ``square_of_escape), (``planar, ``planar_of_square)] do
    let some proof := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless proof.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"

open Lean in
run_cmd do
  let modules := [`Evacuation, `FlowBox, `Chord, `Periodic, `Secants, `ReceiveMean,
    `Square, `Core, `Crossing, `Boxes, `Fields]
  Replay.paths ``planar modules
  Replay.paths ``from_secants (modules ++ [`Extension, `Product, `Charts, `Binary, `Shell,
    `Normalize, `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ,
    `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune,
    `Recap, `Bridge, `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport])

end Poincare
