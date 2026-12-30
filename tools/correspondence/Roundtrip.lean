import Lean.Data.Json

/-! Replay two independent Cantor proofs through the same Omega certificate
target and the same Lean non-surjectivity challenge. Run from the Proofs root. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let out ← IO.Process.output args
  unless out.exitCode == 0 do
    throw <| IO.userError s!"{args.cmd} failed\n{out.stdout}{out.stderr}"
  return out.stdout

private def digest (file : FilePath) : IO Json := do
  let cmd := if Platform.isOSX then "shasum" else "sha256sum"
  let flags := if Platform.isOSX then #["-a", "256"] else #[]
  let result ← run {cmd, args := flags.push file.toString}
  return .str (result.take 64).toString

private def pin (dir : FilePath) (file : String) : IO String := do
  let revision := (← IO.FS.readFile file).trimAscii.toString
  let head ← run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}
  unless head.trimAscii.toString == revision do throw <| IO.userError s!"expected {dir} at {revision}"
  return revision

private def buildReceiver (root : FilePath) : IO String := do
  let log ← run {
    cmd := "mbx", cwd := some (root / ".omega")
    args := #["build", "--locked", "--manifest-path", (root / "receiver/Cargo.toml").toString,
              "--example", "definitions", "--message-format=json"] }
  for line in log.splitOn "\n" do
    let .ok msg := Json.parse line | continue
    if msg.getObjValD "reason" == "compiler-artifact" &&
        (msg.getObjValD "target").getObjValD "name" == "definitions" then
      return ← IO.ofExcept (msg.getObjValAs? String "executable")
  throw <| IO.userError "missing definitions receiver"

private def compile (work src : FilePath) (mathlib : Bool := false) : IO String := do
  let lean ← IO.appPath
  let name := src.fileName.getD ""
  let file := work / name
  IO.FS.writeBinFile file (← IO.FS.readBinFile src)
  let args := #["-j1", "-DwarningAsError=true", "-R", work.toString,
                "-o", (file.withExtension "olean").toString, file.toString]
  let env := #[("LEAN_PATH", some work.toString)]
  if mathlib then
    run {cmd := (lean.withFileName "lake").toString, cwd := some ".out/upstream/mathlib4",
         args := #["env", lean.toString] ++ args, env}
  else run {cmd := lean.toString, cwd := some work, args, env}

private def route (root work : FilePath) (receiver name source : String) : IO Json := do
  let dir := work / name
  IO.FS.createDir dir
  let path := dir / "proof.omg"
  IO.FS.writeFile path (source ++ (← IO.FS.readFile "receiver/envelope.omg"))
  let compiler := root / ".omega"
  discard <| run {
    cmd := (compiler / "target/debug/omega").toString, cwd := some dir
    env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
    args := #["--emit-psi", "proof.psi", "proof.omg"] }
  let certify := fun args => run {cmd := receiver, cwd := some dir, args := #["missing"] ++ args}
  let cert := "missing.certificate"
  discard <| certify #["extract", "proof.psi", cert]
  discard <| certify #["verify", cert]
  IO.print (← certify #["controls", cert])
  let terms ← certify #["terms", cert]
  let rows ← IO.ofExcept (Json.parse terms >>= Json.getArr?)
  IO.FS.writeFile (dir / "terms.json") terms
  let bytes := (← (dir / cert).metadata).byteSize
  IO.println s!"{name} {rows.size} definitions, {bytes} certificate bytes"
  return Json.mkObj [
    ("source_bytes", toJson source.utf8ByteSize), ("reachable_definitions", toJson rows.size),
    ("certificate_bytes", toJson bytes.toNat), ("certificate_sha256", ← digest (dir / cert)),
    ("files", Json.mkObj [("proof.omg", ← digest path), ("proof.psi", ← digest (dir / "proof.psi")),
                         ("terms.json", ← digest (dir / "terms.json"))])]

def main (args : List String) : IO Unit := do
  unless args == [] || args == ["--check"] do
    throw <| IO.userError "usage: lean --run tools/correspondence/Roundtrip.lean [--check]"
  let root ← IO.currentDir
  let bridge := root / "tools/correspondence"
  let omega ← pin ".omega" "omega-revision"
  let mathlib ← pin ".out/upstream/mathlib4" "mathlib-revision"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Lean"
  let receiver ← buildReceiver root
  let work := root / "receiver/target" / s!"roundtrip-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"

  for name in ["Extract", "Lift", "Compare", "Receive"] do
    discard <| compile work (bridge / s!"{name}.lean")
  discard <| compile work "lean/Cantor.lean" true
  let log ← compile work (bridge / "examples/ExportCantor.lean") true
  let [line] := (log.splitOn "\n").filter (·.startsWith "omega-source ")
    | throw <| IO.userError "expected one elaborated Cantor proof"
  let source ← IO.ofExcept (Json.parse (line.dropPrefix "omega-source ").toString >>= Json.getStr?)
  let native ← route root work receiver "native" (← IO.FS.readFile "mathematics/logic/diagonal/cantor.omg")
  let lifted ← route root work receiver "from_lean" source
  if native.getObjValD "certificate_sha256" == lifted.getObjValD "certificate_sha256" then
    throw <| IO.userError "expected distinct Cantor certificates"
  IO.print (← compile work (bridge / "examples/ReceiveCantor.lean") true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Cantor.lean")),
    ("challenge_sha256", ← digest (work / "ReceiveCantor.lean")),
    ("routes", Json.mkObj [("native", native), ("from_lean", lifted)])]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if args == ["--check"] then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/cantor.json")))
    unless report == baseline do throw <| IO.userError s!"compare {work / "report.json"} with the recorded run"
    IO.println "Both routes match the recorded artifact hashes."
    let lean ← IO.appPath
    let costs := root / "tools/dependencies"
    for route in ["native", "translated"] do
      let comparison ← run {
        cmd := (lean.withFileName "lake").toString, cwd := some ".out/upstream/mathlib4",
        args := #["env", lean.toString, "-j1", "-DwarningAsError=true", "--run",
                  (costs / "Closure.lean").toString, work.toString, "ReceiveCantor",
                  "--compare", s!"Challenge.{route}", "Function.cantor_surjective"] }
      let file := s!"{route}.json"
      IO.FS.writeFile (work / file) comparison
      unless comparison == (← IO.FS.readFile (costs / "cantor" / file)) do
        throw <| IO.userError s!"unexpected dependency costs in {work / file}"
    IO.println "Both theorem statements and dependency counts match Mathlib comparisons."
