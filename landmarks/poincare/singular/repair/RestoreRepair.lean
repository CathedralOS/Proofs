import Receive

open Lean

run_meta do
  let names := [`Repair.continueWith, `Repair.insertStep, `Repair.finite,
    `Repair.carry, `Repair.other, `Repair.regularAfter, `Repair.displacement]
  liftM <| Receive.declareModule ((names.zipIdx 4).map Prod.swap) (include_str "module/terms.json")
  for name in names do
    unless (← collectAxioms name).isEmpty do throwError "unexpected axiom in {name}"
