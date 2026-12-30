import ExportLocal
import ReceiveCancel
import ReceiveFrame

open Lean Meta

-- Keep the two applications visible. Compare both the extracted functions
-- and their callers before checking the original unsplit proofs.
run_meta do
  Compare.check [(``Split.remove, ``Transported.observe), (``Split.image, ``Transported.recover_image)]
  Compare.check [(``Split.move, ``Transported.gram_right), (``Split.frame, ``Transported.replace_frame)]
  for (name, first, second, a, b) in [
      ("cancel", "observe", "recover_image", `Native.observe, `Native.image),
      ("frame", "gram_right", "replace_frame", `Native.gram, `Native.frame)] do
    let (native, headers, expected) := if name == "cancel" then
        (include_str "cancel/native/terms.json", include_str "cancel.txt", include_str "cancel/from_lean/source.omg")
      else (include_str "frame/native/terms.json", include_str "frame.txt", include_str "frame/from_lean/source.omg")
    liftM <| Receive.declareModule [(4, a), (5, b)] native
    let source ← Lift.recoveredSource [⟨a, first, true⟩, ⟨b, second, true⟩] headers
    unless source == expected do throwError "changed Omega module during re-export of {name}"

run_meta withoutModifyingEnv do
  for (original, saved, helper) in [
      (``LocalProof.image, ``Transported.recover_image, ``Transported.observe),
      (``LocalProof.frame, ``Transported.replace_frame, ``Transported.gram_right)] do
    let .thmInfo info ← getConstInfo original | throwError "expected theorem"
    let name := original ++ `expanded
    addDecl (.thmDecl {info with name, value := ← Compare.expand [] info.value})
    Compare.check [(name, saved)] (Compare.expand [helper])

-- The carrier occurs only in the types of x and witness. Ignoring such
-- dependencies would produce an open helper. The last premise is not captured.
private theorem indirect (A : Type) (x : A) (P : Prop) (witness : A → P) (q : P) : P :=
  let solve (_ : P) := witness x
  solve q

run_meta withoutModifyingEnv do
  Lift.splitLocal ``indirect `Indirect.solve `Indirect.caller
  let captured ← getConstInfo `Indirect.solve
  unless captured.type == (← getConstInfo ``indirect).type do
    throwError "wrong dependencies in closure of indirect"

  let refuse (action : MetaM Unit) (reason : String) := do
    let accepted ← try
      action
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains reason do throw e
      pure false
    if accepted then throwError "expected refusal for {reason}"
    IO.println s!"refused {reason}"

  let .thmInfo image ← getConstInfo ``LocalProof.image | throwError "missing reference"
  let unused ← lambdaTelescope image.value fun xs body => do
    let .letE n ty v rest nondep := body.consumeMData | throwError "missing local function"
    mkLambdaFVars xs (.letE n ty v (rest.instantiate1 v) nondep)
  addDecl (.thmDecl {image with name := `Unused, value := unused})
  refuse (Lift.splitLocal `Unused `Dead.helper `Dead.caller) "unused local proof"

  -- Double symmetry is mathematically valid. It still changes proof syntax.
  let .thmInfo frame ← getConstInfo ``Split.frame | throwError "missing split proof"
  let changed ← lambdaTelescope frame.value fun xs body => do
    let .app (.app _ a) b := (← inferType body).consumeMData | throwError "expected relation"
    let symm := xs[5]!
    mkLambdaFVars xs (mkApp3 symm b a (mkApp3 symm a b body))
  addDecl (.thmDecl {frame with name := `Twice, value := changed})
  refuse (Compare.check [(``Split.move, ``Transported.gram_right), (`Twice, ``Transported.replace_frame)])
    "different compiled proof body"
