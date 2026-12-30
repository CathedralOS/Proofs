import Callback
import Gap

open Lean

run_meta do
  Lift.splitCallback ``Gap.recover `Split.gap `Split.recover
  let bindings : List Lift.Binding :=
    [⟨`Split.gap, "conjugate_gap", true⟩, ⟨`Split.recover, "small_multiple", true⟩]
  let headers := include_str "headers.txt"
  let source ← Lift.moduleSource bindings headers
  let renamed ← Lift.moduleSource bindings
    ((headers.replace "p: |proof|::Level" "s: |proof|::Level").replace "Strict<p>" "Strict<s>")
  unless renamed.contains "conjugate_gap::<u, v, s, I, R>" do
    throwError "helper ignored the caller's renamed Strict level"
  let accepted ← try
    discard <| Lift.moduleSource bindings (headers.replace "Strict<p>" "Strict<v>")
    pure true
  catch e =>
    unless (← e.toMessageData.toString).contains "invalid Strict level" do throw e
    pure false
  if accepted then throwError "accepted a carrier level as Strict"
  IO.println s!"omega-source {(Json.str source).compress}"
