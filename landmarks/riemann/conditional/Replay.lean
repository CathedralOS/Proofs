import Init

/-!
Native Lean 4.35 replay of the conditional reduction. Run from the Proofs
root. Omega generates the edited sources and the receiver extracts terms.
-/
open System

namespace Replay

structure Layout where
  root : FilePath
  work : FilePath
  upstream : FilePath
  omega : FilePath
  riemann : FilePath

private def run (cwd : FilePath) (cmd : String) (args : Array String)
    (env : Array (String × Option String) := #[]) : IO String := do
  let result ← IO.Process.output {cmd, cwd := some cwd, args, env}
  if result.exitCode != 0 then
    throw <| IO.userError s!"{cmd} {args} exited {result.exitCode}\n{result.stdout}{result.stderr}"
  return result.stdout

private def checkRevision (path : FilePath) (expected : String) : IO Unit := do
  let actual ← run path "git" #["rev-parse", "HEAD"]
  unless actual.trimAscii == expected.trimAscii do
    throw <| IO.userError s!"wrong checkout at {path}, expected {expected}"

private def checkHashes (s : Layout) (manifest : FilePath) : IO Unit := do
  discard <| run s.work "sha256sum" #["-c", manifest.toString]

private def concatenate (files : List FilePath) : IO String := do
  return String.join (← files.mapM IO.FS.readFile)

private def proof (s : Layout) (name : String) (source : FilePath) (output : String) : IO Unit := do
  let dir := s.work / name
  IO.FS.createDir dir
  IO.FS.writeFile (dir / "main.omg") (← concatenate [source, s.root / "receiver/envelope.omg"])
  discard <| run dir (s.omega / "target/debug/omega").toString
    #["--emit-psi", "proof.psi", "main.omg"]
    #[("OMEGA_LIBRARY_ROOT", some (s.omega / "source/library").toString)]
  let terms ← run s.root "receiver/target/debug/examples/definitions"
    #["module", (dir / "proof.psi").toString]
  IO.FS.writeFile (s.work / output) terms

private def checkDigest (path digest : FilePath) : IO Unit := do
  let result ← run "." "sha256sum" #[path.toString]
  unless result.startsWith ((← IO.FS.readFile digest).trimAscii.toString ++ "  ") do
    throw <| IO.userError s!"wrong contents for {path}"

private def generate (s : Layout) (source : FilePath) (target : String)
    (cases : List (String × String)) (digest : Option FilePath := none) : IO FilePath := do
  let (first, _) :: _ := cases | throw <| IO.userError "missing generator input"
  IO.println s!"Generating {target}"
  let batch := if target == "Direct" then s.work else s.work / target
  let inputs := batch / "inputs"
  let results := batch / "results"
  IO.FS.createDirAll inputs
  let mut expected := "case\ttermination\tdetail\n"
  for (name, text) in cases do
    IO.FS.writeFile (inputs / (name ++ ".stdin")) text
    if let some path := digest then checkDigest (inputs / (name ++ ".stdin")) path
    expected := expected ++ name ++ (if name == first then "\treturn\t\n" else "\texit\t65\n")
  discard <| run (source / "sources") (s.omega / "target/debug/omega").toString
    #["run", "--inputs", inputs.toString, "--outputs", results.toString, "build.omg"]
    #[("OMEGA_LIBRARY_ROOT", some (s.omega / "source/library").toString)]
  unless (← IO.FS.readFile (results / "results.tsv")) == expected do
    throw <| IO.userError s!"unexpected control results for {target}"
  return results / (first ++ ".stdout")

private def sourceRange (path : FilePath) (start stop : Nat) : IO String := do
  let rows := (← IO.FS.readFile path).splitOn "\n"
  unless start > 0 && start ≤ stop && stop < rows.length do
    throw <| IO.userError s!"invalid range in {path}"
  return String.intercalate "\n" ((rows.take stop).drop (start - 1)) ++ "\n"

private def projection (s : Layout) (name : String) (source : FilePath) (tail : String) :
    IO (List String) := do
  let script := source / "sources"
  let mut request := ""
  for row in (← IO.FS.readFile (script / "ranges")).trimAscii.toString.splitOn "\n" do
    let [file, lo, hi] := row.splitOn " " | throw <| IO.userError s!"invalid range {row}"
    let path := if file.startsWith "Mathlib/" then
      s.root / ".out/upstream/mathlib4/Mathlib/NumberTheory" / ((file.drop 8).toString ++ ".lean")
    else s.upstream / "src" / (file ++ ".lean")
    request := request ++ (← sourceRange path lo.toNat! hi.toNat!)
  let output ← generate s source name [("source", request ++ tail)] (script / "input.sha256")
  checkDigest output (script / "output.sha256")
  return ((← IO.FS.readFile output).dropSuffix "\n").toString.splitOn "\x00"

private def adapter (s : Layout) : IO Unit := do
  let record := s.riemann / "construction/record"
  let [_, scales, _, construction] ← projection s "EstimateParts" (s.riemann / "estimate") ""
    | throw <| IO.userError "expected four estimate fragments"
  let files := ["Fields", "Limits", "Counts", "Projection", "Realization", "Endpoints"]
  let localSources ← concatenate (files.map fun n => record / (n ++ ".lean"))
  let [_, _, native] ← projection s "RecordParts" record
      (localSources ++ scales ++ "\n" ++ construction ++ "\n")
    | throw <| IO.userError "expected three record fragments"
  let prepared := s.work / "NativeProjection.lean"
  IO.FS.writeFile prepared (native ++ "\n")
  discard <| run s.root "lean" #["-j1", "-DwarningAsError=true", "--run",
    (record / "supply/Prepare.lean").toString, prepared.toString, (s.work / "Projected.lean").toString]

private def restore (s : Layout) : IO Unit := do
  let construction := s.riemann / "construction"
  let record := construction / "record"
  proof s "principal" (record / "principal.omg") "terms.json"
  checkHashes s (record / "supply/artifacts.sha256")
  proof s "sphere" (record / "sphere/defect.omg") "sphere.json"
  checkHashes s (record / "sphere/artifacts.sha256")
  proof s "reflection" (s.riemann / "reflection/primitive.omg") "reflection.json"
  checkHashes s (s.riemann / "reflection/zeta/artifacts.sha256")
  proof s "windows" (construction / "windows.omg") "windows/terms.json"
  proof s "conjugate" (construction / "quadratic/conjugate.omg") "conjugate/terms.json"

private def copy (s : Layout) (path : FilePath) (name : String) : IO Unit := do
  IO.FS.writeFile (s.work / (name ++ ".lean")) (← IO.FS.readFile path)

private def assemble (s : Layout) : IO Unit := do
  let construction := s.riemann / "construction"
  let record := construction / "record"
  let split := record / "splitting"
  let upstream := s.upstream / "src/New"
  let input ← concatenate [construction / "quadratic/Split.lean",
    construction / "quadratic/Realize.lean", construction / "Levels.lean"]
  let input := input ++ (← sourceRange (upstream / "Reduction/Data/Existence.lean") 310 331) ++
    (← IO.FS.readFile (split / "Direct.lean"))
  let direct ← generate s split "Direct" [("direct", input),
    ("renamed", input.replace "lemma Parameters.exists_prime_pair_norm " "lemma Parameters.exists_prime_pair "),
    ("truncated", (input.take 10).toString)]
  copy s direct "Direct"
  checkHashes s (split / "artifacts.sha256")
  let endpoint := s.riemann / "conditional"
  let input ← concatenate [upstream / "Reduction/OneSidedBound.lean", upstream / "Main.lean"]
  let reduction ← generate s endpoint "Reduction" [("endpoint", input),
    ("inequality", input.replace "(star_inequality D)" "(other D)"),
    ("records", input.replace "[eventually_exists_data P " "[other P ")]
  copy s reduction "Reduction"
  checkHashes s (endpoint / "artifacts.sha256")
  adapter s
  for name in ["Rebuild", "Receive"] do
    copy s (s.root / "tools/correspondence" / (name ++ ".lean")) name
  copy s (upstream / "Reduction/PrimeSums.lean") "PrimeSums"
  copy s (record / "supply/Supply.lean") "Supply"
  copy s (record / "sphere/Sphere.lean") "Sphere"
  copy s (record / "Combined.lean") "Combined"
  copy s (s.riemann / "reflection/zeta/Zeta.lean") "Zeta"
  copy s (endpoint / "Conclusion.lean") "Conclusion"

private def compileAll (s : Layout) : IO Unit := do
  let paths ← run s.upstream "lake" #["env", "printenv", "LEAN_PATH"] #[("LEAN_PATH", none)]
  let search := s.work.toString ++ ":" ++ paths.trimAscii.toString
  for name in ["Receive", "Rebuild", "Supply", "Sphere", "Direct", "Combined", "PrimeSums",
      "Projected", "Zeta", "Reduction", "Conclusion"] do
    IO.println s!"Checking {name}"
    let report ← run s.work "lean" #["--tstack=400000", "-j1", "-DautoImplicit=false",
      "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", "-DmaxHeartbeats=4000000",
      "-DwarningAsError=true", "-R", s.work.toString, "-o", (s.work / (name ++ ".olean")).toString,
      (s.work / (name ++ ".lean")).toString]
      #[("LEAN_PATH", some search)]
    IO.print report

def check (prepareOnly : Bool) : IO Unit := do
  let root ← IO.currentDir
  let upstream := root / ".out/upstream/grh-lean/grh"
  let omega := root / ".omega"
  let version ← run root "lean" #["--githash"]
  unless version.trimAscii == "eb6cafb7290e8bd5f2937522d8d804f58f02bafc".toSlice do
    throw <| IO.userError "use the upstream Lean 4.35.0 toolchain"
  checkRevision omega (← IO.FS.readFile (root / "omega-revision"))
  checkRevision upstream "72fead102f663d5c7a407964a13dc0cf9d977207"
  checkRevision (upstream / ".lake/packages/mathlib") "56a005855ea17e0b0958f73ec801ae140b0a1679"
  checkRevision (root / ".out/upstream/mathlib4") (← IO.FS.readFile (root / "mathlib-revision"))
  discard <| run upstream "git" #["diff", "--exit-code", "HEAD", "--", "src", "lake-manifest.json",
    "lakefile.toml", "lean-toolchain"]
  let work := root / ".out" / s!"conditional.{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Replay directory {work}"
  let s : Layout := ⟨root, work, upstream, omega, root / "landmarks/riemann"⟩
  restore s
  assemble s
  if prepareOnly then IO.println "Sources prepared. Lean proofs have not been checked."
  else compileAll s

end Replay

def main : List String → IO Unit
  | [] => Replay.check false
  | ["--prepare"] => Replay.check true
  | _ => throw <| IO.userError "usage: lean --run Replay.lean [--prepare]"
