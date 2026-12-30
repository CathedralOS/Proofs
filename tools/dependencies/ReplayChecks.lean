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
  IO.println "Verified two single replays, four paired replays and ten refusals"
