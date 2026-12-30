import Projectors

open Lean

-- Preserve the entire checked type, including the cutoff and the order of
-- the endpoints. Change only which estimates the caller must supply.
run_cmd do
  let previous ← getConstInfo ``Criterion.fromQuadratic
  let target ← getConstInfo ``Criterion.fromProjectors
  let expected := previous.type.replace fun term =>
    if term.isConstOf ``Projection.LocalEstimates then
      some (mkConst ``Projection.ProjectorEstimates)
    else none
  unless expected != previous.type && target.levelParams.isEmpty && target.type == expected do
    throwError "Changed field choice, premise or endpoint in the projector reduction"
