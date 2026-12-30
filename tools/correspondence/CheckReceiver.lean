import Lean.Data.Json

/-! Run from the Proofs root with the pinned compiler and definitions receiver
already built. The ordinary checks require neither a generated reference file
nor a Mathlib checkout. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output args
  unless result.exitCode == 0 do
    throw <| IO.userError s!"{args.cmd} failed\n{result.stdout}{result.stderr}"
  return result.stdout

def main (args : List String) : IO Unit := IO.FS.withTempDir fun work => do
  let saved ← match args with
    | [] => pure none
    | ["--saved", path] => pure (some (FilePath.mk path))
    | _ => throw <| IO.userError "usage: lean --run tools/correspondence/CheckReceiver.lean [--saved Saved.lean]"
  let root ← IO.currentDir
  let bridge := root / "tools/correspondence"
  let factors := root / "landmarks/riemann/reflection/factors"
  let compiler := root / ".omega"
  let receiver := root / "receiver/target/debug/examples/definitions"
  let omega ← run {cmd := "git", args := #["rev-parse", "HEAD"], cwd := some compiler}
  unless omega.trimAscii == (← IO.FS.readFile "omega-revision").trimAscii &&
      githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Lean and Omega"

  let recover := fun (source : FilePath) (name : String) => do
    let dir := work / name
    IO.FS.createDir dir
    let envelope ← IO.FS.readFile "receiver/envelope.omg"
    IO.FS.writeFile (dir / "main.omg") ((← IO.FS.readFile source) ++ envelope)
    discard <| run {
      cmd := (compiler / "target/debug/omega").toString, cwd := some dir
      env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
      args := #["--emit-psi", "proof.psi", "main.omg"] }
    run {cmd := receiver.toString, cwd := some dir, args := #["module", "proof.psi"]}
  IO.FS.writeFile (work / "terms.json") (← recover (factors / "product.omg") "euler")
  IO.FS.writeFile (work / "proof.json")
    (← recover (root / "landmarks/riemann/inequality/remainder/saving.omg") "remainder")

  let lean := (← IO.appPath).toString
  let compile := fun (name source : String) => do
    let file := work / s!"{name}.lean"
    IO.FS.writeFile file source
    let lint := if name == "Saved" then
        #["-Dlinter.unusedVariables=false", "-Dlinter.defProp=false"]
      else #[]
    let result ← run {
      cmd := lean, cwd := some work, env := #[("LEAN_PATH", some work.toString)]
      args := #["-j1", "-DwarningAsError=true"] ++ lint ++
        #["-R", work.toString, "-o", s!"{name}.olean", file.toString] }
    if name == "ReceiveEuler" && saved.isSome && (result.splitOn " with Saved.d").length != 7 then
      throw <| IO.userError "expected all six saved definitions to match"
    IO.print result
  for name in ["Receive", "ReceiveChecks", "ReceiveModuleChecks"] do
    compile name (← IO.FS.readFile (bridge / s!"{name}.lean"))
  for name in ["Cancel", "Euler"] do
    compile name (← IO.FS.readFile (factors / s!"{name}.lean"))
  compile "FiniteProduct" (← IO.FS.readFile (bridge / "examples/FiniteProduct.lean"))
  compile "Compare" ((← IO.FS.readFile (bridge / "Compare.lean")) ++ "\n" ++
    (← IO.FS.readFile (bridge / "CompareAuthored.lean")))

  let mut challenge ← IO.FS.readFile (bridge / "examples/ReceiveEuler.lean")
  if let some path := saved then
    let report ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/euler.json")))
    let hash ← IO.ofExcept do
      let native ← (← report.getObjVal? "routes").getObjVal? "native"
      native.getObjValAs? String "saved_lean_sha256"
    let file := work / "Saved.lean"
    IO.FS.writeBinFile file (← IO.FS.readBinFile path)
    let digest ← run {cmd := "sha256sum", args := #[file.toString]}
    unless digest.startsWith (hash ++ " ") do throw <| IO.userError "unexpected saved reference"
    compile "Saved" (← IO.FS.readFile file)
    challenge := "import Saved\n" ++ challenge
  compile "ReceiveEuler" challenge
  IO.println "Checked the original remainder and six Euler definitions directly from Psi."
