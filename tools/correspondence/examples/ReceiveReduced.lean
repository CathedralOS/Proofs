import ExportEuler

open Lean Meta

-- The surviving declarations must be identical after expansion, including
-- the data-valued factor and the types that depend on it.
run_meta do
  let pairs := [(`Reduced.separate, ``Native.separate), (`Reduced.impossible, ``Native.impossible),
    (`Reduced.factor, ``Native.factor), (`Reduced.atIndex, ``Native.atIndex),
    (`Reduced.product, ``Native.product)]
  let entries := (pairs.map Prod.fst).zipIdx 4 |>.map Prod.swap
  liftM <| Receive.declareModule entries (include_str "inlined/terms.json")
  Compare.check pairs (Compare.expand [``Native.cancel])

-- Check the refusal reason. Refusing some unrelated malformed proof would
-- make a vacuous control. None of the probes enter the caller's environment.
private def refuse (reason : String) (action : MetaM Unit) : MetaM Unit := do
  let accepted ← try
    action
    pure true
  catch e =>
    unless (← e.toMessageData.toString).contains reason do throw e
    pure false
  if accepted then throwError "expected {reason}"
  IO.println s!"refused {reason}"

run_meta withoutModifyingEnv do
  let .thmInfo imp ← getConstInfo ``Euler.impossible | throwError "missing impossible"
  let .thmInfo product ← getConstInfo ``Euler.productNonzero | throwError "missing product"
  forallTelescope imp.type fun xs target => do
    -- Strengthen vanish to give the result directly.
    unless (← xs.back!.fvarId!.getUserName) == `vanish do throwError "missing zero-factor premise"
    let type ← mkForallFVars xs.pop (← mkArrow target target)
    let value ← mkLambdaFVars xs.pop (mkLambda `vanish .default target (mkBVar 0))
    addDecl (.thmDecl {imp with name := `Granted, type, value})
    refuse "different handwritten type for Granted" <|
      Compare.authored [(``Native.impossible, `Granted)]
  forallTelescope product.type fun xs _ => do
    -- The nonzero unit alone does not prove the nonzero product judgment.
    let some unit ← xs.findM? fun x => return (← x.fvarId!.getUserName) == `unitNZ
      | throwError "missing induction base"
    let type ← mkForallFVars xs (← inferType unit)
    let value ← mkLambdaFVars xs unit
    addDecl (.thmDecl {product with name := `UnitOnly, type, value})
    refuse "different handwritten type for UnitOnly" <|
      Compare.authored [(``Native.factor, ``Euler.factor), (``Native.product, `UnitOnly)]

/--
info: refused expected axiom-free proof of Placeholder
---
warning: declaration uses `sorry`
-/
#guard_msgs in
set_option warningAsError false in
run_meta withoutModifyingEnv do
  let .thmInfo imp ← getConstInfo ``Euler.impossible | throwError "missing impossible"
  addDecl (.thmDecl {imp with name := `Placeholder, value := ← mkSorry imp.type false})
  refuse "expected axiom-free proof of Placeholder" do
    discard <| ReadProof.theoremBody `Placeholder 0
