namespace Poincare.Replay
open Lean DifferentialGeometry.Topology.PiecewiseLinear

-- Exact input types and order, including the universes and the frozen conclusion.
private def contract : Prop :=
  Presentations.{0} → PLApproximationManifold.{0} 3 → PLSmoothingModelCompact.{0} 3 → Problem.Target

run_cmd do
  let target ← getConstInfo ``from_presentation
  let some expected := (← getConstInfo ``contract).value?
    | throwError "Missing presentation contract"
  unless target.levelParams.isEmpty && target.type == expected do
    throwError "Changed presentation assumptions or conclusion"
  paths ``from_presentation [`PoincareAtlas, `PoincareTransport]

end Poincare.Replay
