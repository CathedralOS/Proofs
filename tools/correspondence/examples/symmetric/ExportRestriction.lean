import Intertwine
import Lift

open Lean Meta

run_meta do
  let header := include_str "headers.txt"
  let law : Lift.Binding := ⟨``Restriction.product, "intertwine", true⟩
  let source ← Lift.moduleSource [law] header
  IO.println s!"omega-source {(Json.str source).compress}"

  let refuse (changed reason : String) := do
    let accepted ← try
      discard <| Lift.moduleSource [law] changed
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains reason do throw e
      pure false
    if accepted then throwError "accepted altered carrier levels"
    IO.println s!"refused {reason}"
  refuse (header.replace "L: |proof|::Type<u>" "L: |proof|::Type<p>") "inconsistent universe roles"
  let split := (header.replace "p: |proof|::Level" "v: |proof|::Level, p: |proof|::Level").replace
    "B: |proof|::Type<u>" "B: |proof|::Type<v>"
  refuse split "different carrier universe count"

-- Test the law as a helper too. Eta-expand the elaborated theorem in a
-- fresh declaration and require a single level argument for all three carriers.
run_meta withoutModifyingEnv do
  let .thmInfo law ← getConstInfo ``Restriction.product | throwError "missing product proof"
  let value ← forallTelescope law.type fun xs _ =>
    mkLambdaFVars xs (mkAppN (mkConst law.name (law.levelParams.map Level.param)) xs)
  addDecl (.thmDecl {law with name := `Forward, value})
  let header := include_str "headers.txt"
  let second := header.replace "let intertwine<" "let forward<"
  let source ← Lift.moduleSource [⟨law.name, "intertwine", true⟩, ⟨`Forward, "forward", true⟩]
    (header ++ "\n\n" ++ second)
  unless source.contains "intertwine::<u, p, A, B, L>(" do throwError "wrong level sharing in helper"
  IO.println s!"forward-source {(Json.str source).compress}"
