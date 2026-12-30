import Charge
import Lift

open Lean Inequality.Ramification.Reference

run_meta do
  let header := include_str "headers.txt"
  let source ← Lift.moduleSource [⟨``pool_costs, "pool_costs", true⟩] header
  IO.println s!"omega-source {(Json.str source).compress}"
