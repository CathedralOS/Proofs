import Receive

open Lean

/-! The first proof takes a type and a proposition and returns the proof
of that proposition. The second reuses it with the two universe parameters
permuted. Indices need not be consecutive in a checked declaration slice. -/

private def entries := [(4, `ModuleTest.identity), (7, `ModuleTest.alias)]
private def input := r#"[
  {"index":4,"levels":2,
   "type":["pi",["type",1],["pi",["strict",0],["pi",["var",0],["var",1]]]],
   "body":["lambda",["type",1],["lambda",["strict",0],["lambda",["var",0],["var",0]]]]},
  {"index":7,"levels":2,
   "type":["pi",["type",0],["pi",["strict",1],["pi",["var",0],["var",1]]]],
   "body":["const",4,[1,0]]}]"#

run_meta do
  let .arr #[first, last] ← IO.ofExcept (Json.parse input) | throwError "invalid fixture"
  let refuse (reason : String) (rows : Array Json) (names := entries) := do
    let .error message := Receive.decodeModule names (Json.compress (.arr rows))
      | throwError "expected rejection for {reason}"
    unless message == reason do throwError "expected {reason}, got {message}"
  refuse "unexpected declaration count" #[first]
  refuse "unexpected declaration count" #[first, last, last]
  refuse "unexpected declaration index" #[last, first]
  refuse "unexpected declaration index" #[first, first] [(4, `a), (4, `b)]
  refuse "invalid or duplicate Lean name" #[first, last] [(4, `a), (7, `a)]
  refuse "unexpected receiver fields" #[first, last.setObjVal! "axiom" (.bool true)]
  refuse "unaccounted universe" #[first, last.setObjVal! "levels" (.num 3)]
  let malformed (fragment : String) := do
    let term ← IO.ofExcept (Json.parse fragment)
    return #[first, last.setObjVal! "body" term]
  for (fragment, reason) in [
      (r#"["var",0]"#, "unbound variable"),
      (r#"["axiom","sorryAx"]"#, "unexpected receiver term"),
      (r#"["const",3,[1,0]]"#, "unknown or forward helper"),
      (r#"["const",7,[1,0]]"#, "unknown or forward helper"),
      (r#"["const",8,[1,0]]"#, "unknown or forward helper"),
      (r#"["const",4,[1]]"#, "wrong helper universe arity"),
      (r#"["const",4,[1,2]]"#, "unknown universe"),
      (r#"["const",4,[0,1]]"#, "mixed carrier and Strict universe"),
      (r#"["const",4,[1,1]]"#, "mixed carrier and Strict universe")] do
    refuse reason (← malformed fragment)
  let extraStrict := (last.setObjVal! "levels" (.num 3)).setObjVal! "body"
    (.arr #[.str "const", .num 4, .arr #[.num 2, .num 0]])
  refuse "multiple Strict universes" #[first, extraStrict]
  let deep := (List.range 128).foldl (fun sub _ =>
    Json.arr #[.str "apply", sub, .arr #[.str "type", .num 0]]) (.arr #[.str "type", .num 0])
  refuse "exceeded receiver export budget" #[first, last.setObjVal! "body" deep]

  -- This body is well scoped. The kernel must reject it before the first
  -- declaration becomes visible. A retry under the very same names must work.
  let ty ← IO.ofExcept (last.getObjVal? "type")
  let wrong := Json.compress (.arr #[first, last.setObjVal! "body" ty])
  unless (Receive.decodeModule entries wrong).isOk do throwError "invalid control"
  let accepted ← try
    liftM <| Receive.declareModule entries wrong
    pure true
  catch e =>
    unless (← e.toMessageData.toString).contains "declaration type mismatch" do throw e
    pure false
  if accepted || (← getEnv).contains `ModuleTest.identity then
    throwError "published a rejected module"
  liftM <| Receive.declareModule entries input
  IO.println "Checked helper scopes, universe roles, export bounds and kernel refusal."

example (A : Type u) (p : Prop) (hp : p) : p := ModuleTest.alias A p hp
