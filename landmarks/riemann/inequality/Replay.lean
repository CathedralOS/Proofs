import Lean.Data.Json

/-! Replay the coefficient estimates, finite places, determinant ratios,
short vectors and weighted projection after the saved covolume check. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let out ← IO.Process.output args
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{args.cmd} failed\n{out.stdout}{out.stderr}"
  return out.stdout

private def pin (repo : FilePath) (tool : String) : IO Unit := do
  let rev ← run {cmd := "git", args := #["rev-parse", "HEAD"], cwd := some repo}
  unless rev.trimAscii == (← IO.FS.readFile s!"{tool}-revision").trimAscii do
    throw <| IO.userError s!"expected pinned {tool}"

private def checkParents (evidence reports : FilePath) : IO Unit := do
  let read := fun name => do
    IO.ofExcept <| Json.parse (← IO.FS.readFile (reports / s!"{name}.json"))
  let places ← read "places"
  let moments ← read "moments"
  let stabilizers ← read "stabilizers"
  let volume ← read "covolume"
  unless (← IO.FS.readBinFile (reports / "covolume.json")) ==
      (← IO.FS.readBinFile (evidence / "covolume.json")) do
    throw <| IO.userError "Covolume evidence differs from the recorded result"
  let check := fun (name : String) (hash : Except String String) => do
    let expected ← IO.ofExcept hash
    let source := name ++ ".lean"
    let digest ← run {cmd := "sha256sum", cwd := some evidence, args := #[source]}
    unless digest.startsWith (expected ++ " ") && (← (evidence / (name ++ ".olean")).pathExists) do
      throw <| IO.userError s!"Changed or missing parent {name}"
  for (report, key, names) in [
      (places, "system_modules_sha256", ["Background", "Positive", "Analytic", "Systems"]),
      (volume, "inputs_sha256", ["Field", "Split", "Tower", "Discriminant", "Realize",
        "Projectors", "Divisibility"]),
      (volume, "generated_sha256", ["HeightBase", "Covolume"])] do
    let hashes ← IO.ofExcept (report.getObjVal? key)
    for name in names do check name (hashes.getObjValAs? String name)
  check "Model" (places.getObjValAs? String "model_sha256")
  check "Averaging" (moments.getObjValAs? String "averaging_sha256")
  check "Stabilizers" (stabilizers.getObjValAs? String "stabilizers_sha256")

private def recover (root dir work : FilePath) (name proof : String) : IO FilePath := do
  let target := work / name
  IO.FS.createDir target
  let source ← IO.FS.readFile (dir / (proof ++ ".omg"))
  IO.FS.writeFile (target / "main.omg") (source ++ (← IO.FS.readFile (root / "receiver/envelope.omg")))
  let omega := root / ".omega"
  let compiler : IO.Process.SpawnArgs := {
    cmd := (omega / "target/debug/omega").toString, cwd := some target
    env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)] }
  discard <| run { compiler with args := #["--emit-psi", "proof.psi", "main.omg"] }
  let terms ← run {
    cmd := (root / "receiver/target/debug/examples/definitions").toString, cwd := some target
    args := #["module", "proof.psi"] }
  IO.FS.writeFile (target / "proof.json") terms
  discard <| run {
    cmd := "sha256sum", cwd := some target,
    args := #["-c", (dir / "artifacts.sha256").toString] }
  if name == "normalize_square" then
    let damaged := source.replace "factor, positive(cost)" "factor, positive(price)"
    IO.FS.writeFile (target / "Wrong.omg") damaged
    let out ← IO.Process.output { compiler with args := #["--check", "Wrong.omg"] }
    let msg := out.stdout ++ out.stderr
    unless out.exitCode == 1 && msg.contains "declaration `multiply_bound`" &&
        msg.contains "ArgumentTypeMismatch" do
      throw <| IO.userError "Expected rejection of the wrong scale proof"
  if name == "reach" then
    let damaged := source.replace "positive(n), prior" "positive(next(n)), prior"
    IO.FS.writeFile (target / "Wrong.omg") damaged
    let out ← IO.Process.output { compiler with args := #["--check", "Wrong.omg"] }
    let msg := out.stdout ++ out.stderr
    unless out.exitCode == 1 && msg.contains "declaration `advance_gap`" &&
        msg.contains "ArgumentTypeMismatch" do
      throw <| IO.userError "Expected rejection of the wrong step budget"
  IO.println s!"Checked {name} source, Psi and receiver export"
  return target

def main (args : List String) : IO Unit := do
  let [input, output] := args
    | throw <| IO.userError "usage: lean --run landmarks/riemann/inequality/Replay.lean EVIDENCE NEW_DIRECTORY"
  let root ← IO.currentDir
  let evidence ← IO.FS.realPath input
  let work := root / output
  let base := root / "landmarks/riemann"
  let src := base / "inequality"
  let mathlib := root / ".out/upstream/mathlib4"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Lean"
  pin (root / ".omega") "omega"
  pin mathlib "mathlib"
  checkParents evidence (base / "criterion/reports")
  if ← work.pathExists then throw <| IO.userError s!"Expected a new output directory, found {work}"
  IO.FS.createDir work
  let deps ← run {cmd := "lake", args := #["env", "printenv", "LEAN_PATH"], cwd := some mathlib}
  let search := s!"{work}:{evidence}:{deps.trimAscii}"
  let lean := (← IO.appPath).toString
  let compile := fun (folder : FilePath) (name : String) => do
    let out ← run {
      cmd := lean, cwd := some mathlib, env := #[("LEAN_PATH", some search)],
      args := #["-j1", "-DwarningAsError=true", "-R", folder.toString,
        "-o", (work / (name ++ ".olean")).toString, (folder / (name ++ ".lean")).toString]}
    IO.print out
    IO.println s!"Checked {name}.lean"
  let generate := fun (folder : FilePath) (name : String) (files : List String) => do
    let content ← files.mapM fun file => IO.FS.readFile (src / folder / (file ++ ".lean"))
    let target := if name == "Sharp" then work / "deduct" else work / "joint_cost"
    IO.FS.writeFile (target / (name ++ ".lean")) (String.join content)
    IO.FS.writeFile (target / "covolume.json") (← IO.FS.readFile (evidence / "covolume.json"))
    compile target name
  discard <| recover root (src / "remainder") work "deduct" "saving"
  discard <| recover root (src / "dimension") work "joint_cost" "cost"
  let short ← recover root (src / "short") work "normalize_square" "normalize"
  let reach ← recover root (src / "weighted") work "reach" "reach"
  for name in ["Receive", "ReceiveChecks", "Compare"] do
    let source := root / "tools/correspondence" / (name ++ ".lean")
    IO.FS.writeFile (work / "deduct" / (name ++ ".lean")) (← IO.FS.readFile source)
    compile (work / "deduct") name
  generate "remainder" "Sharp" ["Replay", "Budget", "Comparison", "Endpoint", "Checks"]
  generate "dimension" "Dimension" ["Replay", "Selection", "Budget", "Comparison", "Endpoint", "Checks"]
  for name in ["Adic", "Models", "Realization", "Endpoint", "Checks"] do
    compile (src / "places") name
  for name in ["Products", "Charges", "Bounds", "FromRatios", "RatioChecks",
      "Compression", "Allowance", "SingleLift"] do
    compile (src / "places/ratios") name
  IO.FS.writeFile (short / "covolume.json") (← IO.FS.readFile (evidence / "covolume.json"))
  for name in ["Normalize", "Restriction", "Scale", "Scalar", "Projection", "FromChain"] do
    IO.FS.writeFile (short / (name ++ ".lean")) (← IO.FS.readFile (src / "short" / (name ++ ".lean")))
    compile short name
  for name in ["Price", "Selection", "Tuned"] do
    compile (src / "threshold") name
  IO.FS.writeFile (reach / "Reach.lean") (← IO.FS.readFile (src / "weighted/Reach.lean"))
  compile reach "Reach"
  for name in ["Energy", "Preimage", "Deficit", "Family", "AllowanceWeighted", "Weighted"] do
    compile (src / "weighted") name
  compile (src / "short") "LocalCost"
  IO.FS.writeFile (short / "ChainChecks.lean") (← IO.FS.readFile (src / "short/ChainChecks.lean"))
  compile short "ChainChecks"
  let result := short / "chain.json"
  unless (← IO.FS.readBinFile result) == (← IO.FS.readBinFile (base / "criterion/reports/chain.json")) do
    throw <| IO.userError s!"Changed dependencies or expression counts in {result}"
  IO.println s!"Matched the seven dependency inventories in {result}"
