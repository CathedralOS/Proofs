import Lean.Data.Json

open Lean

private def runChecked (args : IO.Process.SpawnArgs) (failure : Option String := none) :
    IO String := do
  let result ← IO.Process.output args
  if let some expected := failure then
    unless result.exitCode != 0 && result.stderr.contains expected && result.stdout.isEmpty do
      throw <| IO.userError s!"expected refusal '{expected}', got {result.stderr}"
  else if result.exitCode != 0 then
    throw <| IO.userError result.stderr
  return result.stdout

/-- Run from the repository root with a fresh native walker build directory. -/
def main (args : List String) : IO Unit := do
  let [build] := args | throw <| IO.userError "expected a walker build directory"
  let dir := System.FilePath.mk build
  let file := dir / "Example.lean"
  let fixture ← IO.FS.readFile "tools/dependencies/Example.lean"
  IO.FS.writeFile file (fixture ++ "\ntheorem unfinished : True := by sorry\n" ++
    "theorem independent : True := id True.intro\ntheorem dependent : True := independent\n" ++
    "theorem both : True ∧ True := ⟨Example.viaOpaque, Example.clean⟩\n" ++
    "theorem shared : True ∧ True := ⟨Example.viaOpaque, Example.witness⟩\n" ++
    "theorem retained : Example.Tagged Example.witness := Example.witness\n" ++
    "theorem extension : (True = True) := propext Iff.rfl\n")
  discard <| runChecked { cmd := "lean", args := #["-j1", "-R", build,
    "-o", (dir / "Example.olean").toString, file.toString] }
  let invoke (mode root : String) : IO.Process.SpawnArgs :=
    { cmd := (dir / "closure").toString, args := #[build, "Example", mode, root] }
  for root in ["Example.clean", "extension"] do
    let expected ← runChecked (invoke "--summary" root)
    let actual ← runChecked (invoke "--replay" root)
    unless actual == expected do throw <| IO.userError s!"changed graph for {root}"
  for (root, reason) in [("Example.typeOnly", "unexpected axiom Example.witness"),
      ("Example.viaOpaque", "unexpected axiom Example.witness"),
      ("unfinished", "depends on sorryAx"), ("Example.evidence", "expected theorem"),
      ("Example.absent", "expected theorem")] do
    discard <| runChecked (invoke "--replay" root) (some reason)
  let pair (mode left right : String) : IO.Process.SpawnArgs :=
    {cmd := (dir / "closure").toString, args := #[build, "Example", mode, left, right]}
  for (left, right) in [("Example.clean", "independent"), ("independent", "dependent"),
      ("dependent", "independent"), ("extension", "extension")] do
    let expected ← runChecked (pair "--compare" left right)
    let checked ← runChecked (pair "--replay-pair" left right)
    unless checked == expected do throw <| IO.userError s!"changed comparison for {left}, {right}"
  for (left, right, reason) in [
      ("Example.clean", "extension", "different theorem statements"),
      ("Example.clean", "unfinished", "depends on sorryAx"),
      ("Example.viaOpaque", "Example.clean", "unexpected axiom Example.witness"),
      ("Example.clean", "Example.viaOpaque", "unexpected axiom Example.witness"),
      ("Example.typeOnly", "Example.typeOnly", "unexpected axiom Example.witness")] do
    discard <| runChecked (pair "--replay-pair" left right) (some reason)
  let list := dir / "names.txt"
  let audit (root : String) : IO.Process.SpawnArgs :=
    {cmd := (dir / "closure").toString,
     args := #[build, "Example", "--audit", root, "Example.witness", list.toString]}
  IO.FS.writeFile list ""
  let text ← runChecked (audit "Example.typeOnly")
  let other ← IO.ofExcept <| (Json.parse text).bind (·.getObjVal? "other_dependencies")
  unless other.compress == "[\"Example.witness\"]" do throw <| IO.userError "lost type dependency"
  discard <| runChecked (audit "Example.viaOpaque") (some "body dependency mismatch")
  IO.FS.writeFile list "Example.witness\n"
  let result ← runChecked (audit "Example.viaOpaque")
  let path ← IO.ofExcept <| (Json.parse result).bind (·.getObjVal? "body_paths") >>=
    (·.getObjVal? "Example.witness")
  unless path.compress == (toJson ["Example.viaOpaque", "Example.evidence", "Example.witness"]).compress do
    throw <| IO.userError "wrong path through opaque proof"
  discard <| runChecked (audit "Example.typeOnly") (some "body dependency mismatch")
  discard <| runChecked (audit "unfinished") (some "depends on sorryAx")
  IO.FS.writeFile list "Example.witness\nExample.witness\n"
  discard <| runChecked (audit "Example.viaOpaque") (some "body dependency mismatch")
  let localRun (args : Array String) : IO.Process.SpawnArgs :=
    {cmd := (dir / "closure").toString, args := #[build, "Example", "--within", "Example"] ++ args}
  let report ← runChecked (localRun #["--", "Example.clean", "Example.viaOpaque"])
  let #[clean, indirect] ← IO.ofExcept <| (Json.parse report) >>= (·.getObjVal? "results") >>= (·.getArr?)
    | throw <| IO.userError "expected two local costs"
  unless (← IO.ofExcept (clean.getObjVal? "body_references")).compress == "[]" &&
      (← IO.ofExcept (indirect.getObjVal? "body_references")).compress ==
        (toJson ["Example.evidence", "Example.witness"]).compress &&
      (← IO.ofExcept (indirect.getObjVal? "total_nodes")).compress == "5" do
    throw <| IO.userError "unexpected local boundary or opaque references"
  discard <| runChecked (localRun #["--", "Example.clean", "Example.typeOnly"])
    (some "different theorem statements")
  discard <| runChecked (localRun #["Example", "--", "Example.clean", "Example.viaOpaque"])
    (some "repeated declaration")
  let opportunity (root : String) (names : Array String) : IO.Process.SpawnArgs :=
    {cmd := (dir / "closure").toString, args := #[build, "Example", "--opportunities", root] ++ names}
  for (root, candidate, exclusive, nodes) in [
      ("both", "Example.viaOpaque", 2, 3),
      ("shared", "Example.viaOpaque", 1, 2),
      ("retained", "retained", 0, 0)] do
    let output ← runChecked (opportunity root #[candidate])
    let #[row] ← IO.ofExcept <| (Json.parse output) >>= (·.getObjVal? "candidates") >>= (·.getArr?)
      | throw <| IO.userError "expected one candidate"
    for (key, expected) in [("exclusive_declarations", exclusive), ("exclusive_nodes", nodes),
        ("body_nodes", 1), ("upper_bound", nodes + 1)] do
      unless (← IO.ofExcept (row.getObjValAs? Nat key)) == expected do
        throw <| IO.userError s!"wrong {key} for {root}"
  discard <| runChecked (opportunity "Example.clean" #["Example.viaOpaque"]) (some "unreachable theorem")
  discard <| runChecked (opportunity "both" #["Example.witness"]) (some "expected theorem")
  discard <| runChecked (opportunity "unfinished" #["unfinished"]) (some "depends on sorryAx")
  IO.println "Verified two single replays, four paired replays, two audits, a local comparison, three dependency bounds and nineteen refusals"
