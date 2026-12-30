import Lift
import Recovery

open Lean

-- Only the declaration header and the elaborated Lean proof are inputs.
run_meta do
  let headers := include_str "headers.txt"
  let emit (name : Name) := Lift.moduleSource [⟨name, "recover_height", true⟩] headers
  let result ← emit ``Determinant.recover
  unless result == (← emit ``Renamed.recover) do
    throwError "renaming a binder or a local subtotal changed the translated proof"
  IO.println s!"omega-source {(Json.str result).compress}"
