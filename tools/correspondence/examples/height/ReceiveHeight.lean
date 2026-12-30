import Receive
import Compare
import Recovery

open Lean Meta

run_meta do
  liftM <| Receive.declareModule [(4, `Native.recovered)] (include_str "native/terms.json")
  liftM <| Receive.declareModule [(4, `Saved.recovered)] (include_str "from_lean/terms.json")
  Compare.check [(`Native.recovered, `Saved.recovered)]
  Compare.authored [(`Saved.recovered, ``Determinant.recover)]

-- Each control is a valid Lean theorem. Require a refusal for the changed
-- judgment or body, even when proof irrelevance would conceal the change.
run_meta do
  let .thmInfo original ← getConstInfo ``Determinant.recover | throwError "expected a theorem"
  let refuse (name : Name) (type value : Expr) (reason : String) : MetaM Unit := do
    addDecl (.thmDecl { original with name, type, value })
    let accepted ← try
      Compare.authored [(``Saved.recovered, name)]
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains s!"different handwritten {reason} for {name}" do
        throw e
      pure false
    if accepted then throwError "accepted replacement {name}"
    IO.println s!"refused {name}"
  forallTelescope original.type fun xs target => do
    -- The scaled height is already an assumption, and is strictly less
    -- work than deriving the unscaled height at the requested cost.
    let some integral ← xs.findM? fun x => return (← x.fvarId!.getUserName) == `integral
      | throwError "missing scaled-height assumption"
    refuse `ScaledOnly (← mkForallFVars xs (← inferType integral)) (← mkLambdaFVars xs integral) "type"
    -- Grant the desired height in place of the volume comparison.
    unless (← xs.back!.fvarId!.getUserName) == `comparison do throwError "missing comparison"
    let identity := mkLambda `comparison .default target (mkBVar 0)
    refuse `Granted (← mkForallFVars xs.pop (← mkArrow target target))
      (← mkLambdaFVars xs.pop identity) "type"
  let identity := mkLambda `proof .default original.type (mkBVar 0)
  refuse `ExtraApplication original.type (mkApp identity original.value) "proof body"
