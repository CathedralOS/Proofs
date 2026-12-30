import Init

open System

/-- Run the real scanner against a temporary checkout so that failures in
   a worker, a split module or the commit pin cannot disturb a real inventory. -/
def main : IO Unit := IO.FS.withTempDir fun dir => do
  let lean := (← IO.appPath).toString
  let base ← IO.Process.run {cmd := lean, args := #["--print-prefix"]}
  let lib := FilePath.mk base.trimAscii.toString / "lib/lean"
  let sample := dir / "library with spaces"
  let privatePart := sample / "Init/Data/Array.olean.private"
  IO.FS.createDirAll (sample / "Init/Data/Array")
  for stem in ["Init/Data/Array", "Init/Data/Array/TakeDrop", "Init/Data/ArrayLike"] do
    for suffix in [".olean", ".olean.server", ".olean.private"] do
      let file := stem ++ suffix
      let original := if stem.endsWith "Like" then "Init/Data/Array" ++ suffix else file
      IO.FS.writeBinFile (sample / file) (← IO.FS.readBinFile (lib / original))
  IO.FS.createDir (dir / "inventory")
  for file in ["inventory/Scan.lean", "inventory/Theorems.lean", "lean-revision"] do
    IO.FS.writeFile (dir / file) (← IO.FS.readFile file)
  let target := dir / "result.jsonl"
  let scan := fun name => IO.Process.output {
    cmd := lean, cwd := some dir, env := #[("LEAN", some lean)]
    args := #["--run", "inventory/Scan.lean", "result.jsonl", "--library", sample.toString,
              "--module-prefix", name] }
  let name := "Init.Data.Array"
  let expected := r#"{"exported":["Array.exists_of_uset","List.exists_of_set"],"module":"Init.Data.Array.TakeDrop","private":["_private.Init.Data.Array.TakeDrop.0.Array.exists_of_uset._simp_1_1"]}
{"exported":[],"module":"Init.Data.Array","private":[]}
"#
  IO.FS.writeFile target "prior"
  let ok ← scan name
  unless ok.exitCode == 0 && ok.stdout.contains "2 modules, 2 exported and 1 private" &&
      (← IO.FS.readFile target) == expected do
    throw <| IO.userError s!"Unexpected inventory\n{ok.stdout}{ok.stderr}"
  let reject := fun query reason => do
    let result ← scan query
    unless result.exitCode != 0 && (result.stdout ++ result.stderr).contains (reason : String) do
      throw <| IO.userError s!"Expected {reason}\n{result.stdout}{result.stderr}"
    unless (← IO.FS.readFile target) == expected &&
        !(← dir.readDir).any (·.fileName.startsWith ".inventory-") do
      throw <| IO.userError "Failed scan damaged published data or left a staging directory"
  reject "Init.Data.Arr" "No compiled Lean modules"
  IO.FS.removeFile privatePart
  reject name "incomplete module data"
  let worker := dir / "inventory/Theorems.lean"
  IO.FS.writeFile worker "def main : IO Unit := pure ()\n"
  reject name "Missing module output"
  IO.FS.writeFile worker "def main : IO Unit := IO.println r#\"{\"module\":\"Wrong\"}\"#\n"
  reject (name ++ ".TakeDrop") "Unexpected module name"
  IO.FS.writeFile worker "def main : IO Unit := IO.println r#\"{\"module\":\"Init.Data.Array.TakeDrop\",\"exported\":[\"f\"],\"private\":[\"f\"]}\"#\n"
  reject (name ++ ".TakeDrop") "Ambiguous printed theorem name"
  IO.FS.writeFile (dir / "lean-revision") "untrusted\n"
  reject name "Expected Lean commit"
  IO.println "Verified exact inventory bytes, prefix selection, six refusals and atomic publication."
