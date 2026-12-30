import Divisibility

open Lean

-- Keep the exact arithmetic quantifiers, field construction and endpoints.
run_cmd Lean.Elab.Command.liftTermElabM do
  let previous ← getConstInfo ``Criterion.fromProjectors
  let target ← getConstInfo ``Criterion.fromDivisibility
  let expected := previous.type.replace fun term =>
    if term.isConstOf ``Projection.ProjectorEstimates then
      some (mkConst ``Projection.DivisibilityEstimates)
    else none
  unless expected != previous.type && target.levelParams.isEmpty && target.type == expected do
    throwError "Changed field choice, premise or endpoint in the divisibility reduction"
  let some estimates := (← getConstInfo ``Projection.ProjectorEstimates).value?
    | throwError "Missing projector estimates"
  let some revised := (← getConstInfo ``Projection.DivisibilityEstimates).value?
    | throwError "Missing divisibility estimates"
  let replacement := estimates.replace fun term =>
    if term.isConstOf ``Inequality.Isometry.Inputs then
      some (mkConst ``Inequality.Divisibility.Inputs)
    else none
  -- The two copies of the numeral 45 have separate OfNat proof constants.
  unless replacement != estimates && (← Lean.Meta.isDefEq revised replacement) do
    throwError "Changed the data, cutoff or arithmetic scales for a local system"
