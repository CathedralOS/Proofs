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

private structure Proof where
  source : String
  original : String
  mutation : String
  declaration : String

private def exportProof (root src work : FilePath) (proof : Proof) : IO Unit := do
  let omega := root / ".omega"
  let compiler : IO.Process.SpawnArgs := {
    cmd := (omega / "target/debug/omega").toString, cwd := some work,
    env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)] }
  let source := (← IO.FS.readFile (src / proof.source)) ++ (← IO.FS.readFile "receiver/envelope.omg")
  IO.FS.writeFile (work / "main.omg") source
  discard <| run {compiler with args := #["--emit-psi", "proof.psi", "main.omg"]}
  let receiver := root / "receiver/target/debug/examples/definitions"
  let terms ← run {cmd := receiver.toString, cwd := some work, args := #["module", "proof.psi"]}
  IO.FS.writeFile (work / "proof.json") terms
  IO.print (← run {
    cmd := "sha256sum", cwd := some work,
    args := #["-c", (src / "artifacts.sha256").toString]})
  let bad := source.replace proof.original proof.mutation
  IO.FS.writeFile (work / "Wrong.omg") bad
  let test ← IO.Process.output {compiler with args := #["--check", "Wrong.omg"]}
  let log := test.stdout ++ test.stderr
  IO.FS.writeFile (work / "wrong.log") log
  unless bad != source && test.exitCode == 1 && log.contains proof.declaration &&
      log.contains "ArgumentTypeMismatch" do
    throw <| IO.userError s!"Expected a type mismatch in {proof.declaration}"

def main (args : List String) : IO Unit := do
  let stabilizer := args == ["--stabilizer"]
  let adelic := args == ["--adelic"]
  unless args.isEmpty || args == ["--points"] || args == ["--classes"] || stabilizer || adelic do
    throw <| IO.userError "usage: lean --run Replay.lean [--points|--classes|--stabilizer|--adelic]"
  let root ← IO.currentDir
  let mathlib := root / ".out/upstream/mathlib4"
  pin (root / ".omega") "omega-revision"
  pin mathlib "mathlib-revision"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "Expected the pinned Lean compiler"
  let src := root / "landmarks/riemann/inequality/ramification"
  let classes := args == ["--classes"]
  let scalars := root / "landmarks/riemann/construction/scalars"
  let route := if adelic then "adelic" else if stabilizer then "stabilizer"
    else if classes then "classes" else "orbit"
  let work := root / ".out" / s!"{route}-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"
  if adelic then
    exportProof root scalars work ⟨"valuation.omg", "morph(z,b)", "morph(a,b)", "unit_value"⟩
    IO.FS.writeBinFile (work / "valuation.json") (← IO.FS.readBinFile (work / "proof.json"))
  else if stabilizer then
    exportProof root (src / route) work
      ⟨"gap.omg", "grow(i,quotient(i),big)", "grow(i,scale(i),big)", "conjugate_gap"⟩
    IO.FS.writeBinFile (work / "gap.json") (← IO.FS.readBinFile (work / "proof.json"))
  else if classes then
    exportProof root (src / "classes") work
      ⟨"unique.omg", "in_level(s,t,hs,ht)", "in_level(s,t,ht,hs)", "unique_left"⟩
  else
    exportProof root src work
      ⟨"orbit.omg", "reverse(y(next(i)), y(i), sy(i))", "reverse(y(next(i)), y(i), sx(i))", "next_slot"⟩
  let reports := root / "landmarks/riemann/criterion/reports"
  let baseline := if adelic then "principal.json" else if stabilizer then "classes.json"
    else if classes then "routes.json" else "chain.json"
  IO.FS.writeFile (work / baseline) (← IO.FS.readFile (reports / baseline))
  let paths ← run {cmd := "lake", cwd := some mathlib, args := #["env", "printenv", "LEAN_PATH"]}
  let lean ← IO.appPath
  let common := ["ReceiveOrbit", "Orbit", "Differences", "Level", "Cut", "RealizeCut",
      "FromOrbits", "OrbitChecks"]
  let extra := if args != ["--points"] then [] else
    ["FreePoints", "Scalars", "FromPoints", "PointChecks", "Residues", "FromResidues",
      "ResidueChecks", "LocalCost", "Routes"]
  let classFiles := ["ReceiveUnique", "ClassReps", "ClassForms", "ClassAction", "TranslateForms",
    "ClassCut", "FromClasses", "FromLevelClasses", "Witnesses", "ClassChecks"]
  let principalFiles := ["ReceiveGap", "UnitaryTrace", "Sharpness", "TraceTest", "PrincipalSize",
    "TrivialStabilizer", "ScalarLevel", "FromPrincipal", "PrincipalChecks"]
  let scalarFiles := ["Supported", "UnitValue", "InsertKernel", "InsertLevel", "Separate",
    "ChosenLevel", "ScalarChecks"]
  let matrixFiles := ["MatrixLevel", "FiniteGroup", "AdelicScaling", "FromAdeles", "AdelicChecks"]
  let modules := if adelic then scalarFiles ++ matrixFiles else if stabilizer then principalFiles
    else if classes then classFiles else common ++ extra
  for name in modules do
    let dir := if scalarFiles.contains name then scalars
      else if classes || stabilizer || adelic then src / route
      else if name == "LocalCost" then root / "landmarks/riemann/inequality/short"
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
    if name == "ReceiveUnique" || name == "ReceiveGap" || name == "UnitValue" then
      let original := if adelic then "morph _ _" else if stabilizer then "grow i (quotient i) big"
        else "chain _ _ _ (solve _ _ _ h) (assoc _ _ _)"
      let target := if adelic then "Quadratic.Level.Reference.unit_value"
        else if stabilizer then "Inequality.Ramification.Reference.conjugate_gap"
        else "Inequality.Ramification.Reference.move_right"
      let detour := (← IO.FS.readFile file).replace original s!"id ({original})"
      let wrong := work / "Detour.lean"
      IO.FS.writeFile wrong detour
      let out ← IO.Process.output {
        cmd := lean.toString, args := #["-j1", "-DwarningAsError=true", wrong.toString],
        env := #[("LEAN_PATH", some s!"{work}:{paths.trimAscii}")] }
      let refusal := out.stdout ++ out.stderr
      IO.FS.writeFile (work / "detour.log") refusal
      unless out.exitCode == 1 && refusal.contains
          s!"different compiled proof body for {target}" do
        throw <| IO.userError "Expected rejection of an extra application of id"
  if !args.isEmpty then
    let report := if adelic then "adelic.json" else if stabilizer then "principal.json"
      else if classes then "classes.json" else "routes.json"
    unless (← IO.FS.readBinFile (work / report)) == (← IO.FS.readBinFile (reports / report)) do
      throw <| IO.userError s!"Changed dependency inventory in {report}"
    IO.println s!"Reproduced {report}"
