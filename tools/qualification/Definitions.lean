import Lean.Data.Json

/-! Run the Omega source generator once, then check each declaration in
    a fresh directory with the selected compiler and its own library. -/
open System

private structure Pair where
  label : String
  valid : String := "p : P"
  invalid : String := "p : Q"
  required : List String := ["declaration `give`", "TypeMismatch"]

private def pairs : Array Pair := #[
  {label := "constant"}, {label := "generic"}, {label := "helper"},
  {label := "static"}, {label := "mixed"},
  {label := "match", valid := "head", invalid := "tail",
   required := ["declaration `fold`", "ArgumentTypeMismatch"]},
  {label := "recursion", valid := "fold on tail", invalid := "fold on xs",
   required := ["recursive mathematical call must use a recursive field", "`fold`"]}]

private def labels := pairs.map (·.label)

private structure Options where
  checkout : Option FilePath := none
  binary : Option FilePath := none
  profile : String := "release"
  selected : Array String := #[]

private def parse (opts : Options) : List String → IO Options
  | "--checkout" :: path :: tail => parse {opts with checkout := some path} tail
  | "--binary" :: path :: tail => parse {opts with binary := some path} tail
  | "--profile" :: mode :: tail => do
    unless ["debug", "release"].contains mode do throw <| IO.userError s!"unknown profile {mode}"
    parse {opts with profile := mode} tail
  | "--case" :: name :: tail => do
    unless labels.contains name do throw <| IO.userError s!"unknown case {name}"
    parse {opts with selected := opts.selected.push name} tail
  | [] => do
    if opts.binary.isSome && opts.checkout.isNone then throw <| IO.userError "--binary requires --checkout"
    return opts
  | _ => throw <| IO.userError "expected --checkout PATH, --profile MODE, --binary PATH or --case NAME"

private def revision (dir : FilePath) : IO String := do
  return (← IO.Process.run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}).trimAscii.toString

private def generate : IO (Array String) := IO.FS.withTempDir fun work => do
  let pin ← IO.FS.realPath ".omega"
  unless (← revision pin) == (← IO.FS.readFile "omega-revision").trimAscii.toString do
    throw <| IO.userError "unexpected Omega generator revision"
  let output := work / "frames"
  discard <| IO.Process.run {
    cmd := (pin / "target/debug/omega").toString
    cwd := some "tools/qualification/definitions"
    env := #[("OMEGA_LIBRARY_ROOT", some (pin / "source/library").toString)]
    args := #["run", "--outputs", output.toString, "build.omg"] }
  unless (← IO.FS.readFile (output / "termination.tsv")) == "psi\treturn\n" do
    throw <| IO.userError "Omega source generator did not return normally"
  let digest ← IO.FS.realPath "tools/qualification/definitions/frames.sha256"
  discard <| IO.Process.run {cmd := "sha256sum", cwd := some output, args := #["-c", digest.toString]}
  let frames := ((← IO.FS.readFile (output / "stdout")).splitOn (String.singleton (Char.ofNat 0))).toArray
  unless frames.size == 2 * labels.size + 1 && frames.back? == some "" do
    throw <| IO.userError "incomplete declaration pairs"
  return frames.pop

private def probe (path : FilePath) (profile : String) (opts : Options)
    (frames : Array String) : IO Bool := do
  let root ← IO.FS.realPath path
  let compiler ← match opts.binary with
    | some path => IO.FS.realPath path
    | none => pure (root / "target" / profile / "omega")
  let library := root / "source/library"
  let modern ← (library / "core/proof/foundation.omg").pathExists
  IO.println s!"{root} at {← revision root} ({compiler})"
  let mut passed := true
  for name in (if opts.selected.isEmpty then labels else opts.selected) do
    IO.println s!"  {name}"
    let index := labels.idxOf name
    let some pair := pairs[index]? | throw <| IO.userError s!"unknown case {name}"
    for claim in #[pair.valid, pair.invalid], i in [:2] do
      let source := frames[2 * index + i]!
      let text := if modern then source.replace "/core/foundation.omg" "/core/proof/foundation.omg" else source
      let output ← IO.FS.withTempDir fun dir => do
        IO.FS.writeFile (dir / "give.omg") text
        IO.Process.output {
          cmd := if Platform.isOSX then "gtimeout" else "timeout"
          args := #["60", compiler.toString, "--check", "give.omg"]
          cwd := some dir, env := #[("OMEGA_LIBRARY_ROOT", some library.toString)] }
      let log := output.stdout ++ output.stderr
      let good := if i == 0 then output.exitCode == 0 && log.contains "compiled "
        else output.exitCode == 1 && pair.required.all (log.contains ·)
      let verdict := if good then "PASS" else "FAIL"
      IO.println s!"  {verdict}  {claim}  exit {output.exitCode}"
      unless good do
        passed := false
        IO.println log.trimAscii
  return passed

def main (args : List String) : IO UInt32 := do
  let opts ← parse {} args
  let frames ← generate
  let targets : List (FilePath × String) := match opts.checkout with
    | some path => [(path, opts.profile)]
    | none => [(".omega", "debug"), ("../Omega", "release")]
  let mut passed := true
  for (path, profile) in targets do
    try
      unless ← probe path profile opts frames do passed := false
    catch err =>
      IO.eprintln s!"FAIL {path} ({profile}): {err}"
      passed := false
  return if passed then 0 else 1
