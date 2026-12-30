import Lean.Util.Path

/-! Run after SingularChart, inheriting the same LEAN_PATH. -/
open Lean System

private def run (job : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output job
  unless result.exitCode == 0 do
    throw <| IO.userError s!"{job.cmd} failed\n{result.stdout}{result.stderr}"
  return result.stdout

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw <| IO.userError "usage: lean --run Replay.lean"
  let root ← IO.currentDir
  let here := root / "landmarks/poincare/singular/repair"
  let omega := root / ".omega"
  let pin ← run {cmd := "git", cwd := some omega, args := #["rev-parse", "HEAD"]}
  unless pin.trimAscii == (← IO.FS.readFile "omega-revision").trimAscii &&
      githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Omega and Lean"
  let some inherited ← IO.getEnv "LEAN_PATH" | throw <| IO.userError "expected SingularChart on LEAN_PATH"
  let lean := (← IO.appPath).toString
  let units := #["Rebuild", "RestoreRepair", "FiniteRepair"]
  discard <| run {cmd := lean, args := #["-j1", "-DwarningAsError=true", "--run",
    "tools/dependencies/Fresh.lean"] ++ units}
  let work := root / ".out/poincare" / s!"repair-{← IO.monoNanosNow}"
  IO.FS.createDirAll work
  IO.println s!"Evidence in {work}"

  let source ← IO.FS.readFile (here / "finite.omg")
  let envelope ← IO.FS.readFile "receiver/envelope.omg"
  let emit := fun (name text : String) => do
    let dir := work / name
    IO.FS.createDir dir
    IO.FS.writeFile (dir / "main.omg") (text ++ envelope)
    return ({
      cmd := (omega / "target/debug/omega").toString, cwd := some dir,
      env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)],
      args := #["--emit-psi", "proof.psi", "main.omg"]} : IO.Process.SpawnArgs)
  discard <| run (← emit "module" source)
  let dir := work / "module"
  let terms ← run {
    cmd := (root / "receiver/target/debug/examples/definitions").toString,
    cwd := some dir, args := #["module", "proof.psi"]}
  IO.FS.writeFile (dir / "terms.json") terms
  let hash := if Platform.isOSX then "shasum" else "sha256sum"
  let flags := if Platform.isOSX then #["-a", "256"] else #[]
  IO.print (← run {
    cmd := hash, cwd := some work,
    args := flags ++ #["-c", (here / "artifacts.sha256").toString]})

  for (name, decl, before, after) in [
      ("budget", "insert_step", "initial, half(e), halve(e, positive), done", "initial, e, positive, done"),
      ("old-map", "continue_with", "prior(q, transfer", "prior(p, transfer"),
      ("old-point", "other", "prior(x, here, exclude(x, z, s, away, out))", "prior(x, here, out)")] do
    let [left, right] := source.splitOn before | throw <| IO.userError s!"missing unique mutation {name}"
    let result ← IO.Process.output (← emit name (left ++ after ++ right))
    let log := result.stdout ++ result.stderr
    IO.FS.writeFile (work / name / "refusal.log") log
    unless result.exitCode == 1 && log.contains "ArgumentTypeMismatch" &&
        log.contains s!"declaration `{decl}`" && !(← (work / name / "proof.psi").pathExists) do
      throw <| IO.userError s!"unexpected result for {name}\n{log}"
    IO.println s!"Refused {name} in {decl}"

  for name in units do
    let src := if name == "Rebuild" then root / "tools/correspondence" else here
    let file := work / s!"{name}.lean"
    IO.FS.writeBinFile file (← IO.FS.readBinFile (src / s!"{name}.lean"))
    let log ← run {
      cmd := lean, env := #[("LEAN_PATH", some s!"{work}:{inherited}")],
      args := #["-j1", "-DwarningAsError=true", "-DmaxHeartbeats=400000", "-DmaxSynthPendingDepth=3",
        "-R", work.toString, "-o", (file.withExtension "olean").toString, file.toString]}
    IO.FS.writeFile (work / s!"{name}.log") log
    IO.print log
