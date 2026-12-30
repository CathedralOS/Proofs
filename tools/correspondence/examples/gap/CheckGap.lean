import ExportGap
import ReceiveGap

open Lean Meta

-- Compare native and translated definitions. Expanding the one added
-- helper must recover the original lambda, including its dependent domain.
run_meta do
  liftM <| Receive.declareModule [(4, `Native.gap), (5, `Native.recover)] (include_str "native/terms.json")
  Compare.check [(`Native.gap, ``Transported.conjugate_gap), (`Native.recover, ``Transported.small_multiple)]
  Compare.check [(``Split.gap, ``Transported.conjugate_gap), (``Split.recover, ``Transported.small_multiple)]
  Compare.check [(``Gap.recover, ``Transported.small_multiple)] (Compare.expand [``Transported.conjugate_gap])
  let source ← Lift.recoveredSource
    [⟨`Native.gap, "conjugate_gap", true⟩, ⟨`Native.recover, "small_multiple", true⟩]
    (include_str "headers.txt")
  unless source == (include_str "from_lean/source.omg") do
    throwError "native re-export changed the canonical module"

-- Introduce a redundant second invocation of the consumer, ignoring the
-- first witness. It proves the same proposition. Its callback captures
-- the consumer and its body no longer matches the saved proof.
run_meta withoutModifyingEnv do
  let .thmInfo original ← getConstInfo ``Gap.recover | throwError "missing reference"
  let arity ← forallTelescope original.type fun xs _ => pure xs.size
  let value ← lambdaBoundedTelescope original.value arity fun xs body => do
    let .app fn arg := body.consumeMData | throwError "expected an application"
    let duplicate ← lambdaTelescope arg fun ys _ => mkLambdaFVars ys body
    mkLambdaFVars xs (mkApp fn duplicate)
  addDecl (.thmDecl {original with name := `Duplicate, value})
  let refuse (action : MetaM Unit) (reason : String) : MetaM Unit := do
    let accepted ← try
      action
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains reason do throw e
      pure false
    if accepted then throwError "accepted altered proof"
    IO.println s!"refused {reason}"
  refuse (Lift.splitCallback `Duplicate `Unexpected.helper `Unexpected.caller) "callback captures its consumer"
  refuse (Compare.check [(`Duplicate, ``Transported.small_multiple)]
    (Compare.expand [``Transported.conjugate_gap])) "different compiled proof body"
