import Lift
import ReceiveEuler

/-! Re-export the complete checked Omega proof from Lean. In the second
export, inline exactly one helper and redirect the product induction. -/
open Lean

private def bindings (helper : Bool) (impossible product : Name) : List Lift.Binding :=
  [⟨``Native.separate, "separate", true⟩] ++
  (if helper then [⟨``Native.cancel, "cancel", true⟩] else []) ++
  [⟨impossible, "impossible", true⟩, ⟨``Native.factor, "factor", false⟩,
   ⟨``Native.atIndex, "at_index", true⟩, ⟨product, "product_nonzero", true⟩]

run_meta do
  let headers := include_str "headers.txt"
  let native ← Lift.recoveredSource (bindings true ``Native.impossible ``Native.product) headers
  IO.println s!"native-source {(Json.str native).compress}"
  let .defnInfo proof ← getConstInfo ``Native.impossible | throwError "missing single-factor proof"
  let .defnInfo product ← getConstInfo ``Native.product | throwError "missing product argument"
  let expanded ← Compare.expand [``Native.cancel] proof.value
  unless proof.value.getUsedConstantsAsSet.contains ``Native.cancel &&
      !expanded.getUsedConstantsAsSet.contains ``Native.cancel do
    throwError "expected to inline cancel"
  addDecl (.defnDecl {proof with name := `Expanded.impossible, value := expanded})
  let redirected := product.value.replace fun
    | .const ``Native.impossible us => some (mkConst `Expanded.impossible us)
    | _ => none
  unless redirected != product.value do throwError "product proof never uses impossible"
  addDecl (.defnDecl {product with name := `Expanded.product, value := redirected})
  let reduced ← Lift.recoveredSource (bindings false `Expanded.impossible `Expanded.product) headers
  IO.println s!"omega-source {(Json.str reduced).compress}"
