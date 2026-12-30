namespace Poincare.Replay
open Lean DifferentialGeometry.Topology.PiecewiseLinear

private def extinctionContract : Prop :=
  Extinction.Histories.{0} → PLApproximationManifold.{0} 3 → PLSmoothingModelCompact.{0} 3 →
    Problem.Target

run_cmd do
  let target ← getConstInfo ``from_extinction
  let some expected := (← getConstInfo ``extinctionContract).value?
    | throwError "Missing extinction contract"
  unless target.levelParams.isEmpty && target.type == expected do
    throwError "Changed extinction assumptions or conclusion"
  paths ``from_extinction [`PoincareAtlas, `PoincareTransport]

end Poincare.Replay
