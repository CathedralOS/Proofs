import Mean
import Lift

open Lean Poincare.Secants.Reference

run_meta do
  let bindings := [
    Lift.Binding.mk ``return_from_secant "return_from_secant" true,
    Lift.Binding.mk ``average_nonzero "average_nonzero" true]
  let source ← Lift.moduleSource bindings (include_str "headers.txt")
  IO.println s!"omega-source {(Json.str source).compress}"
