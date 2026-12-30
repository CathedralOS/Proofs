import Lean.Data.Json
import Lean.Elab.Term
import Std.Data.HashSet

open Lean System

namespace Inventory

def usage := "lean --run inventory/Scan.lean OUTPUT [--library DIR] [--module-prefix NAME] [--check-mathlib]\n\
  Scan the pinned Lean distribution or a compiled library. A prefix selects a module and its descendants.\n\
  --check-mathlib also requires exactly the source modules at mathlib-revision."

structure Options where
  output : Option FilePath := none
  library : Option FilePath := none
  modulePrefix : String := ""
  checkMathlib : Bool := false

def parse (args : List String) (opts : Options := {}) : IO Options := do
  match args with
  | [] => return opts
  | "--library" :: path :: rest => parse rest { opts with library := some path }
  | "--module-prefix" :: name :: rest => parse rest { opts with modulePrefix := name }
  | "--check-mathlib" :: rest => parse rest { opts with checkMathlib := true }
  | value :: rest =>
    if value.startsWith "--library=" then
      parse rest { opts with library := some (value.drop 10).toString }
    else if value.startsWith "--module-prefix=" then
      parse rest { opts with modulePrefix := (value.drop 16).toString }
    else if value.startsWith "-" || opts.output.isSome then
      throw <| IO.userError s!"Unexpected argument {value}\n{usage}"
    else parse rest { opts with output := some value }

/-- Sort each directory by components, so e.g. Init/Data/Bool precedes Init/Data.olean.
Skip symlinked directories to avoid leaving the library or following a cycle. -/
partial def collect (lib rel : FilePath) (parts : List String) : IO (Array FilePath) := do
  let entries ← (lib / rel).readDir
  let mut result := #[]
  for entry in entries.qsort (·.fileName < ·.fileName) do
    let path := if rel.toString.isEmpty then FilePath.mk entry.fileName else rel / entry.fileName
    if (← entry.path.symlinkMetadata).type == .dir then
      result := result ++ (← collect lib path parts)
    else if path.extension == some "olean" &&
        (path.withExtension "").components.take parts.length == parts then
      result := result.push path
  return result

def moduleName (file : FilePath) := String.intercalate "." (file.withExtension "").components

def checkMathlib (root : FilePath) (files : Array FilePath) : IO Unit := do
  let pin := (← IO.FS.readFile (root / "mathlib-revision")).trimAscii.toString
  let paths ← IO.Process.run {
    cmd := "git", cwd := some (root / ".out/upstream/mathlib4"),
    args := #["ls-tree", "-rz", "--name-only", pin, "--", "Mathlib.lean", "Mathlib"] }
  let names := ((paths.splitOn "\x00").filter (·.endsWith ".lean")).map (moduleName ∘ FilePath.mk)
  unless names.toArray.qsortOrd == (files.map moduleName).qsortOrd do
    throw <| IO.userError s!"Inventory differs from the tracked Mathlib modules at {pin}"
  IO.println s!"Matched all {files.size} tracked Mathlib modules"

/-- Reading modules maps their compiled data into the worker's address space.
A fresh process for each batch releases the previous mappings before the next batch. -/
def writeRows (lean : String) (root lib : FilePath) (files : Array FilePath)
    (out : IO.FS.Handle) : IO (Nat × Nat) := do
  let worker := (root / "inventory/Theorems.lean").toString
  let mut published := 0
  let mut internal := 0
  for start in [0:files.size:128] do
    let batch := files.extract start (start + 128)
    let raw ← IO.Process.run {
      cmd := lean, args := #["--run", worker, lib.toString] ++ batch.map toString }
    let rows := ((raw.replace "\r\n" "\n").dropSuffix "\n").toString.splitOn "\n"
    unless rows.length == batch.size do
      throw <| IO.userError s!"Missing module output in batch starting at {batch[0]!}"
    for file in batch, line in rows do
      let row ← IO.ofExcept (Json.parse line)
      let name ← IO.ofExcept (row.getObjValAs? String "module")
      unless name == moduleName file do
        throw <| IO.userError s!"Unexpected module name for {file}: {name}"
      let shown ← IO.ofExcept (row.getObjValAs? (Array String) "exported")
      let hidden ← IO.ofExcept (row.getObjValAs? (Array String) "private")
      if (Std.HashSet.ofArray (shown ++ hidden)).size != shown.size + hidden.size then
        throw <| IO.userError s!"Ambiguous printed theorem name in {name}"
      published := published + shown.size
      internal := internal + hidden.size
      out.putStrLn line
  out.flush
  return (published, internal)

elab "sourceFile" : term => return Lean.mkStrLit (← Lean.getFileName)

def scan (opts : Options) (output : FilePath) : IO Unit := do
  let root ← IO.FS.realPath (((FilePath.mk sourceFile).parent.getD ".") / "..")
  let pin := (← IO.FS.readFile (root / "lean-revision")).trimAscii.toString
  let lean := (← IO.getEnv "LEAN").filter (!·.isEmpty) |>.getD (← IO.appPath).toString
  let version := (← IO.Process.run {cmd := lean, args := #["--version"]}).trimAscii.toString
  unless pin == githash && version.contains pin do
    throw <| IO.userError s!"Expected Lean commit {pin}. Driver {githash}, worker {version}"
  IO.println version
  let lib ← match opts.library with
    | some path => IO.FS.realPath path
    | none => do
      let base ← IO.Process.run { cmd := lean, args := #["--print-prefix"] }
      IO.FS.realPath (FilePath.mk base.trimAscii.toString / "lib/lean")
  let parts := if opts.modulePrefix.isEmpty then [] else opts.modulePrefix.splitOn "."
  let files ← collect lib "" parts
  if files.isEmpty then throw <| IO.userError s!"No compiled Lean modules found in {lib}"
  if opts.checkMathlib then checkMathlib root files
  let parent := output.parent.getD "."
  IO.FS.createDirAll parent
  let dir := parent / s!".inventory-{← IO.Process.getPID}-{← IO.monoNanosNow}"
  IO.FS.createDir dir
  try
    let staged := dir / "theorems.jsonl"
    let (shown, hidden) ← IO.FS.withFile staged .writeNew (writeRows lean root lib files)
    IO.FS.rename staged output
    IO.println s!"{pin}: {files.size} modules, {shown} exported and {hidden} private theorem declarations. Inventory: {output}"
  finally
    IO.FS.removeDirAll dir

end Inventory

def main (args : List String) : IO Unit := do
  if args.contains "--help" || args.contains "-h" then return ← IO.println Inventory.usage
  let opts ← Inventory.parse args
  let some output := opts.output | throw <| IO.userError Inventory.usage
  Inventory.scan opts output
