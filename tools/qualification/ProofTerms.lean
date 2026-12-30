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
  unless cases.size == 67 && (cases.map (·.names.size)).sum == 133 do
    throw <| IO.userError "expected 67 modules and 133 proof controls"
  return cases

/-- Require a distinct mutation site for every saved proof reached by a
landmark. Both libraries use a helper named advance, so match within each
landmark and its shared mathematics rather than by name alone. -/
private def coverage (cases : Array Probe) (subject report root : String) (count : Nat) : IO Unit := do
  let file := "landmarks/" ++ subject ++ "/" ++ report
  let data ← IO.ofExcept <| Lean.Json.parse (← IO.FS.readFile file)
  let paths ← IO.ofExcept <| data.getObjVal? "body_paths" >>= Lean.Json.getObj?
  unless paths.size == count && data.getObjValD "namespace" == "Transported" &&
      data.getObjValD "other_dependencies" == .arr #[] &&
      (data.getObjValD "graph").getObjValD "root" == .str root do
    throw <| IO.userError s!"unexpected proof inventory in {file}"
  let modules := cases.filter fun p =>
    p.path.startsWith s!"landmarks/{subject}/" || p.path.startsWith "mathematics/"
  for (name, path) in paths.toList do
    let chain ← IO.ofExcept path.getArr?
    unless name.startsWith "Transported." && chain[0]? == some (.str root) &&
        chain.back? == some (.str name) do
      throw <| IO.userError s!"broken proof path from {root} to {name}"
    let step := (name.dropPrefix "Transported.").toString
    unless (modules.filter fun p => p.names.contains step).size == 1 do
      throw <| IO.userError s!"expected one mutation for {name} under {subject}"
  IO.println s!"{root}: all {count} saved names have mutation rules."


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

private def stage (file : FilePath) (fresh : Bool) (text : String) : IO Unit := do
  if fresh then IO.FS.writeFile file text
  else unless (← IO.FS.readFile file) == text do
    throw <| IO.userError s!"stale proof batch at {file}"

private def batch (work : FilePath) (fresh : Bool) (cases : Array Probe) :
    IO (Array (Array String)) := do
  let pin ← IO.FS.realPath ".omega"
  unless (← revision pin) == (← IO.FS.readFile "omega-revision").trimAscii.toString do
    throw <| IO.userError "expected the pinned Omega checkout"
  let app ← IO.FS.realPath "tools/qualification/mutations"
  let inputs := work / "inputs"
  let outputs := work / "outputs"
  if fresh then IO.FS.createDirAll inputs
  let mut expected := #[]
  for p in cases, i in [:cases.size] do
    let input := p.rules ++ "\n" ++ (← IO.FS.readFile p.path)
    stage (inputs / s!"module{i}.stdin") fresh input
    expected := expected.push s!"module{i}\treturn\t"
  let (sample, refusals) := controls
  stage (inputs / "sample.stdin") fresh sample
  expected := expected.push "sample\treturn\t"
  for (name, input) in refusals do
    stage (inputs / (name ++ ".stdin")) fresh input
    expected := expected.push s!"{name}\texit\t65"
  if fresh then
    discard <| IO.Process.run {
      cmd := (pin / "target/debug/omega").toString, cwd := some app
      env := #[("OMEGA_LIBRARY_ROOT", some (pin / "source/library").toString)]
      args := #["run", "--inputs", inputs.toString, "--outputs", outputs.toString, "build.omg"] }
  let results ← IO.FS.lines (outputs / "results.tsv")
  unless results == (#["case\ttermination\tdetail"] ++ expected.qsortOrd) do
    throw <| IO.userError s!"unexpected Omega statuses in {outputs / "results.tsv"}"
  let some original := (sample.splitOn "\n\n")[1]? | throw <| IO.userError "missing sample"
  let expectedSample := String.intercalate nul [original, original.replace "= p;" "= P;",
    original.replace "give(P, p)" "P", ""]
  unless (← IO.FS.readFile (outputs / "sample.stdout")) == expectedSample do
    throw <| IO.userError "unexpected sample mutations"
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
  stage combined fresh framed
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
  let cases ← probes
  coverage cases "riemann" "criterion/reports/witnesses-paths.json" "Criterion.fromWitnesses" 79
  coverage cases "poincare" "approximation/target.json" "Poincare.Approximation.target" 37
  if args == ["--coverage"] then return 0
  let (saved, args) := match args with
    | "--recheck" :: dir :: rest => (some (FilePath.mk dir), rest)
    | _ => (none, args)
  let work := saved.getD ((← IO.currentDir) / ".out" / s!"proof-terms-{← IO.monoNanosNow}")
  let target ← match args with
    | ["--generate"] => do
      if saved.isSome then throw <| IO.userError "cannot generate while rechecking"
      pure none
    | [] => do
      unless saved.isSome do throw <| IO.userError "expected a generation mode or compiler path"
      pure none
    | [path] => pure (some (path, FilePath.mk path / "target/release/omega"))
    | [path, "--binary", exe] => pure (some (path, FilePath.mk exe))
    | _ => throw <| IO.userError "usage: lean --run tools/qualification/ProofTerms.lean (--coverage | --generate | --recheck DIR [CHECKOUT [--binary PATH]] | CHECKOUT [--binary PATH])"
  let resolved ← target.mapM fun (path, exe) => do
    let compiler ← IO.FS.realPath exe
    return (← IO.FS.realPath path, compiler)
  IO.println s!"Evidence in {work}"
  (← IO.getStdout).flush
  let all ← batch work saved.isNone cases
  let some (checkout, compiler) := resolved | return 0
  IO.println s!"{← revision checkout} {compiler}"
  check compiler (checkout / "source/library") cases all
