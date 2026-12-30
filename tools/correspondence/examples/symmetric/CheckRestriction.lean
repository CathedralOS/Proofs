import ExportRestriction
import ReceiveRestrict

open Lean Meta

run_meta do
  -- The independent landmark reader installed the Lean-first proof.
  -- Compare it with the handwritten body after substituting its local steps.
  Compare.authored [(``Transported.intertwine, ``Restriction.product)]
  liftM <| Receive.declareModule [(4, `Native.law)] (include_str "native/terms.json")
  Compare.check [(`Native.law, ``Transported.intertwine)]
  let canonical ← Lift.recoveredSource [⟨`Native.law, "intertwine", true⟩] (include_str "headers.txt")
  unless canonical == (include_str "from_lean/source.omg") do
    throwError "different canonical Omega re-export"

  -- Reconstruct the forwarding control separately. Its body must use all
  -- three carriers and exactly the same arguments in the original order.
  liftM <| Receive.declareModule [(4, `Control.law), (5, `Control.forward)]
    (include_str "forward/terms.json")
  Compare.check [(`Control.law, ``Transported.intertwine)]
  let .defnInfo forward ← getConstInfo `Control.forward | throwError "missing forwarding proof"
  unless forward.levelParams.length == 1 && (← collectAxioms forward.name).isEmpty do
    throwError "unexpected axioms or universe count"
  lambdaTelescope forward.value fun xs body => do
    let expected := mkAppN (mkConst `Control.law (forward.levelParams.map Level.param)) xs
    unless expected == body do throwError "wrong shared-level application"
  IO.println "Verified forwarding through three carriers at one universe."
