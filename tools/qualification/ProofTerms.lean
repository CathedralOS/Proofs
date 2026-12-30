import Lean.Data.Json

/-! File and process adapter for the Omega proof mutation program.
The generator always runs with the Proofs pin, independently of the
compiler being qualified. Run from the repository root. -/
open System

private structure Probe where
  path : String
  names : Array String := #[]
  rules : String := ""

private def probes : IO (Array Probe) := do
  let mut cases : Array Probe := #[]
  for line in (← IO.FS.lines "tools/qualification/cases.tsv") do
    let [path, name, old, replacement] := line.splitOn "\t"
      | throw <| IO.userError s!"malformed rule {line}"
    if cases.back?.map (·.path) != some path then
      if cases.any (·.path == path) then throw <| IO.userError s!"noncontiguous rules for {path}"
      cases := cases.push {path}
    let some p := cases.back? | throw <| IO.userError "missing module"
    if p.names.contains name then throw <| IO.userError s!"duplicate control for {name}"
    let rules := p.rules ++ s!"{name}\t{old}\t{replacement}\n"
    cases := cases.pop.push {p with rules, names := p.names.push name}
  unless cases.size == 24 && (cases.map (·.names.size)).sum == 53 do
    throw <| IO.userError "expected 24 modules and 53 proof controls"
  return cases

private def nul := String.singleton (Char.ofNat 0)

-- These cases go through the same Omega parser in the same invocation.
private def controls : String × List (String × String) :=
  let source := "\nuse {omega}/language/core/foundation.omg as proof;\n" ++
    "let give(P: |proof|::Strict<0>, p: P): P = p;\n" ++
    "public let use_it(P: |proof|::Strict<0>, p: P): P = give(P, p);\n"
  let first := "give\tp;\tP;\n"
  let second := "use_it\tgive(P, p)\tP\n"
  let rest := second ++ source
  (first ++ rest, [("missing", "give\tabsent\tP;\n" ++ rest),
   ("duplicate", first ++ rest ++ "// p;\n"),
   ("unchanged", "give\tp;\tp;\n" ++ rest),
   ("prefix", "giv\tp;\tP;\n" ++ rest),
   ("signature", "give\tgive(P:\tP;\n" ++ rest),
   ("outside", "give\tgive(P, p)\tP;\n" ++ rest),
   ("extra_field", "give\tp;\tP;\tother\n" ++ rest),
   ("omitted", first ++ source), ("reordered", second ++ first ++ source),
   ("nul", nul), ("cr", "\r"), ("oversize", String.ofList (List.replicate 16385 'a'))])

private def revision (dir : FilePath) : IO String := do
  return (← IO.Process.run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}).trimAscii.toString

private def generate (work : FilePath) (cases : Array Probe) : IO (Array (Array String)) := do
  let pin ← IO.FS.realPath ".omega"
  unless (← revision pin) == (← IO.FS.readFile "omega-revision").trimAscii.toString do
    throw <| IO.userError "expected the pinned Omega checkout"
  let app ← IO.FS.realPath "tools/qualification/mutations"
  let inputs := work / "inputs"
  let outputs := work / "outputs"
  IO.FS.createDirAll inputs
  let mut expected := #[]
  for p in cases, i in [:cases.size] do
    let input := p.rules ++ "\n" ++ (← IO.FS.readFile p.path)
    IO.FS.writeFile (inputs / s!"module{i}.stdin") input
    expected := expected.push s!"module{i}\treturn\t"
  let (sample, refusals) := controls
  IO.FS.writeFile (inputs / "sample.stdin") sample
  expected := expected.push "sample\treturn\t"
  for (name, input) in refusals do
    IO.FS.writeFile (inputs / (name ++ ".stdin")) input
    expected := expected.push s!"{name}\texit\t65"
  discard <| IO.Process.run {
    cmd := (pin / "target/debug/omega").toString, cwd := some app
    env := #[("OMEGA_LIBRARY_ROOT", some (pin / "source/library").toString)]
    args := #["run", "--inputs", inputs.toString, "--outputs", outputs.toString, "build.omg"] }
  let results ← IO.FS.lines (outputs / "results.tsv")
  unless results == (#["case\ttermination\tdetail"] ++ expected.qsortOrd) do
    throw <| IO.userError s!"unexpected Omega statuses in {outputs / "results.tsv"}"
  let mut all := #[]
  let mut framed := ""
  for p in cases, i in [:cases.size] do
    let bytes ← IO.FS.readFile (outputs / s!"module{i}.stdout")
    let frames := (bytes.splitOn nul).toArray
    unless frames.size == p.names.size + 2 && frames.back? == some "" &&
        frames[0]? == some (← IO.FS.readFile p.path) do
      throw <| IO.userError s!"changed original or frame count for {p.path}"
    all := all.push frames.pop
    framed := framed ++ bytes
  let combined := work / "modules.bin"
  IO.FS.writeFile combined framed
  let flags := if Platform.isOSX then #["-a", "256"] else #[]
  let digest ← IO.Process.run {
    cmd := if Platform.isOSX then "shasum" else "sha256sum"
    args := flags.push combined.toString }
  let recorded := (← IO.FS.readFile (app / "output.sha256")).trimAscii.toString
  unless recorded.length == 64 && digest.startsWith (recorded ++ " ") do
    throw <| IO.userError s!"changed generated modules in {combined}"
  IO.println s!"Verified {framed.utf8ByteSize} framed bytes and {refusals.length} generator refusals."
  return all

private def check (compiler library : FilePath) (cases : Array Probe)
    (all : Array (Array String)) : IO UInt32 := do
  let modern ← (library / "core/proof/foundation.omg").pathExists
  let mut good := true
  for p in cases, frames in all do
    for name in #[""] ++ p.names, source in frames do
      let text := if modern then source.replace "/core/foundation.omg" "/core/proof/foundation.omg" else source
      let output ← IO.FS.withTempDir fun dir => do
        IO.FS.writeFile (dir / "proof.omg") text
        IO.Process.output {
          cmd := if Platform.isOSX then "gtimeout" else "timeout"
          args := #["120", compiler.toString, "--check", "proof.omg"]
          cwd := some dir, env := #[("OMEGA_LIBRARY_ROOT", some library.toString)] }
      let log := output.stdout ++ output.stderr
      let passed := if name.isEmpty then output.exitCode == 0 && log.contains "compiled "
        else output.exitCode == 1 && log.contains s!"declaration `{name}`" && log.contains "TypeMismatch"
      let kind := if name.isEmpty then "original" else "mutation of " ++ name
      IO.println s!"{if passed then "PASS" else "FAIL"} {p.path} {kind}"
      unless passed do IO.println log
      good := good && passed
  return if good then 0 else 1

def main (args : List String) : IO UInt32 := do
  let work := (← IO.currentDir) / ".out" / s!"proof-terms-{← IO.monoNanosNow}"
  let target ← match args with
    | ["--generate"] => pure none
    | [path] => pure (some (path, FilePath.mk path / "target/release/omega"))
    | [path, "--binary", exe] => pure (some (path, FilePath.mk exe))
    | _ => throw <| IO.userError "usage: lean --run tools/qualification/ProofTerms.lean (--generate | CHECKOUT [--binary PATH])"
  let resolved ← target.mapM fun (path, exe) => do
    let compiler ← IO.FS.realPath exe
    return (← IO.FS.realPath path, compiler)
  IO.println s!"Evidence in {work}"
  (← IO.getStdout).flush
  let cases ← probes
  let all ← generate work cases
  let some (checkout, compiler) := resolved | return 0
  IO.println s!"{← revision checkout} {compiler}"
  check compiler (checkout / "source/library") cases all
