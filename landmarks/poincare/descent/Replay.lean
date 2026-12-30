import Lean

/-! Specialize the saved descent proof without changing the leaf theorem statements. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) (failure : Option String := none) : IO String := do
  let out ← IO.Process.output args
  let log := out.stdout ++ out.stderr
  match failure with
  | none =>
    unless out.exitCode == 0 do throw <| IO.userError log
  | some message =>
    unless out.exitCode == 1 && log.contains message do
      throw <| IO.userError s!"Expected {message}\n{log}"
  return out.stdout

private def split (text boundary : String) : IO (String × String) := do
  let [left, right] := text.splitOn boundary
    | throw <| IO.userError s!"Expected one occurrence of {boundary}"
  return (left, right)

private def assemble (src : FilePath) : IO String := do
  let leaf := src.parent.get! / "leaf"
  let read := fun folder name => do
    let text ← IO.FS.readFile (folder / (name ++ ".lean"))
    return String.intercalate "\n" ((text.splitOn "\n").filter (!·.startsWith "import "))
  let mut code := "import Bridge\n" ++ (← IO.FS.readFile (src / "Descent.lean"))
  for name in ["Ends", "Puncture", "Joint"] do
    code := code ++ (← read (src.parent.get! / "one-tube") name)
  code := code ++ (← read leaf "Incidence")
  let (before, smaller) ← split (← read leaf "Terminal") "theorem smaller "
  let (proof, after) ← split smaller "theorem singleton "
  let some boundary := (proof.splitOn " := by\n").head? | throw <| IO.userError "Missing signature"
  let (_, projected) ← split (← read src "Projection") "theorem projected "
  let (specialization, _) ← split projected "\nend Poincare.Leaf"
  code := code ++ before ++ "theorem projected " ++ specialization ++
    "\ntheorem smaller " ++ boundary ++ " := by\n  exact projected E ne at_end cut\n\n" ++
    "theorem singleton " ++ after
  for name in ["Removal", "Count", "Split", "Decomposition"] do
    code := code ++ (← read leaf name)
  return code ++ "\nrun_cmd Poincare.Replay.paths ``Poincare.Leaf.count_all [`Bridge, `Walk]\n"

def main (args : List String) : IO Unit := do
  let [input] := args | throw <| IO.userError "Expected the separation replay directory"
  let root ← IO.currentDir
  let sep ← IO.FS.realPath input
  let src := root / "landmarks/poincare/descent"
  let omega := root / ".omega"
  let pin ← run {cmd := "git", cwd := some omega, args := #["rev-parse", "HEAD"]}
  unless pin.trimAscii == (← IO.FS.readFile "omega-revision").trimAscii &&
      githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "Expected pinned Omega and Lean"
  unless (← IO.FS.readFile (sep / "dependencies.txt")) ==
      (← IO.FS.readFile "landmarks/poincare/separation/dependencies.txt") do
    throw <| IO.userError "Changed separation proof inventory"
  let work := root / ".out/poincare" / s!"leaf-{← IO.monoNanosNow}" / "descent"
  IO.FS.createDirAll work
  IO.println s!"Evidence in {work}"
  let compiler : IO.Process.SpawnArgs := {
    cmd := (omega / "target/debug/omega").toString, cwd := some work,
    env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)] }
  let source := (← IO.FS.readFile (src / "descent.omg")) ++ (← IO.FS.readFile "receiver/envelope.omg")
  let recover := fun file psi json text => do
    IO.FS.writeFile (work / file) text
    discard <| run {compiler with args := #["--emit-psi", psi, file]}
    let terms ← run {
      cmd := (root / "receiver/target/debug/examples/definitions").toString,
      args := #["module", psi], cwd := some work}
    IO.FS.writeFile (work / json) terms
  recover "main.omg" "proof.psi" "descent.json" source
  discard <| run {cmd := "sha256sum", cwd := some work, args := #["-c", (src / "artifacts.sha256").toString]}
  let paths ← run {cmd := "lake", cwd := some ".out/upstream/mathlib4", args := #["env", "printenv", "LEAN_PATH"]}
  let output := root / ".out/poincare"
  let search := s!"{sep}:{output}/atlas/replay/build:{output}/homology/build:{paths.trimAscii}"
  let check := fun file => do
    return ({
      cmd := (← IO.appPath).toString, cwd := some work,
      env := #[("LEAN_PATH", some search)], args := #["-j1", "-DwarningAsError=true", (work / file).toString]} : IO.Process.SpawnArgs)
  IO.FS.writeFile (work / "Projected.lean") (← assemble src)
  let log ← run (← check "Projected.lean")
  IO.FS.writeFile (work / "projection.log") log
  let expected ← IO.FS.readFile (src / "dependencies.txt")
  for name in ["decompose", "count_all"] do
    let prefixText := s!"Omega path Poincare.Leaf.{name} -> "
    let lines := (log.splitOn "\n").filter (·.startsWith prefixText)
    let names := lines.map fun line => (line.splitOn " -> ").getLast!
    unless String.intercalate "\n" names.toArray.qsortOrd.toList ++ "\n" == expected do
      throw <| IO.userError s!"Unexpected saved dependencies for {name}: {names}"
    IO.println s!"{name} uses all {names.length} saved definitions."
  IO.FS.writeFile (work / "Wrong.omg") (source.replace "rev(c, start)" "rev(d, start)")
  discard <| run {compiler with args := #["--check", "Wrong.omg"]} (some "ArgumentTypeMismatch")
  recover "Detour.omg" "detour.psi" "detour.json"
    (source.replace "chain(x, prefix, back)" "bridge(reach(d, c), chain(x, prefix, back))")
  let reference ← IO.FS.readFile (src / "Descent.lean")
  IO.FS.writeFile (work / "Detour.lean") (reference.replace "descent.json" "detour.json")
  discard <| run (← check "Detour.lean")
    (some "different compiled proof body for Poincare.Descent.Reference.no_return")
  IO.println "Rejected the wrong witness and the changed proof body."
