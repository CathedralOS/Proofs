import Lean

/-! Replay the saved orbit arguments in the Lean arithmetic reduction. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output args
  unless result.exitCode == 0 do
    throw <| IO.userError s!"{args.cmd} failed\n{result.stdout}{result.stderr}"
  return result.stdout

private def pin (dir : FilePath) (revision : String) : IO Unit := do
  let head ← run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}
  unless head.trimAscii == (← IO.FS.readFile revision).trimAscii do
    throw <| IO.userError s!"Expected {revision} for {dir}"

private def exportProof (root src work : FilePath) : IO Unit := do
  let omega := root / ".omega"
  let compiler : IO.Process.SpawnArgs := {
    cmd := (omega / "target/debug/omega").toString, cwd := some work,
    env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)] }
  let source := (← IO.FS.readFile (src / "orbit.omg")) ++ (← IO.FS.readFile "receiver/envelope.omg")
  IO.FS.writeFile (work / "main.omg") source
  discard <| run {compiler with args := #["--emit-psi", "proof.psi", "main.omg"]}
  let receiver := root / "receiver/target/debug/examples/definitions"
  let terms ← run {cmd := receiver.toString, cwd := some work, args := #["module", "proof.psi"]}
  IO.FS.writeFile (work / "proof.json") terms
  IO.print (← run {
    cmd := "sha256sum", cwd := some work,
    args := #["-c", (src / "artifacts.sha256").toString]})
  let bad := source.replace "reverse(y(next(i)), y(i), sy(i))" "reverse(y(next(i)), y(i), sx(i))"
  IO.FS.writeFile (work / "Wrong.omg") bad
  let test ← IO.Process.output {compiler with args := #["--check", "Wrong.omg"]}
  let log := test.stdout ++ test.stderr
  IO.FS.writeFile (work / "wrong.log") log
  unless bad != source && test.exitCode == 1 && log.contains "next_slot" &&
      log.contains "ArgumentTypeMismatch" do
    throw <| IO.userError "Expected a type mismatch in the second form's shift law"

def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--points"] do
    throw <| IO.userError "usage: lean --run Replay.lean [--points]"
  let root ← IO.currentDir
  let mathlib := root / ".out/upstream/mathlib4"
  pin (root / ".omega") "omega-revision"
  pin mathlib "mathlib-revision"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "Expected the pinned Lean compiler"
  let src := root / "landmarks/riemann/inequality/ramification"
  let work := root / ".out" / s!"orbit-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"
  exportProof root src work
  IO.FS.writeFile (work / "chain.json") (← IO.FS.readFile "landmarks/riemann/criterion/reports/chain.json")
  let paths ← run {cmd := "lake", cwd := some mathlib, args := #["env", "printenv", "LEAN_PATH"]}
  let lean ← IO.appPath
  let common := ["ReceiveOrbit", "Orbit", "Differences", "Level", "Cut", "RealizeCut",
      "FromOrbits", "OrbitChecks"]
  let extra := if args.isEmpty then [] else
    ["FreePoints", "Scalars", "FromPoints", "PointChecks", "Residues", "FromResidues",
      "ResidueChecks", "LocalCost", "Routes"]
  for name in common ++ extra do
    let dir := if name == "LocalCost" then root / "landmarks/riemann/inequality/short"
      else if extra.contains name then src / "points" else src
    let file := work / s!"{name}.lean"
    IO.FS.writeBinFile file (← IO.FS.readBinFile (dir / s!"{name}.lean"))
    let log ← run {
      cmd := lean.toString,
      env := #[("LEAN_PATH", some s!"{work}:{paths.trimAscii}")],
      args := #["-j1", "-DwarningAsError=true", "-R", work.toString,
        "-o", (file.withExtension "olean").toString, file.toString]}
    IO.print log
    IO.FS.writeFile (work / s!"{name}.log") log
  unless extra.isEmpty do
    let reference := root / "landmarks/riemann/criterion/reports/routes.json"
    unless (← IO.FS.readBinFile (work / "routes.json")) == (← IO.FS.readBinFile reference) do
      throw <| IO.userError "Changed point-route dependency inventory"
    IO.println "Verified seven conditional statement and cost records"
