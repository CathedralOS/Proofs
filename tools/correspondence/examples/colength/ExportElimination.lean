import Elimination
import Lift

open Lean Inequality.Ramification.Reference

run_meta do
  let header := include_str "headers.txt"
  let source ← Lift.moduleSource [⟨``shear_row, "shear_row", true⟩] header
  IO.println s!"omega-source {(Json.str source).compress}"
