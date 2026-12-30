import Lean.Data.Json

/-! Extract handwritten Lean proofs, save them in Omega and check the
returned kernel terms against Lean callers. Run from the Proofs root. -/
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
  if file != src then IO.FS.writeBinFile file (← IO.FS.readBinFile src)
  let args := #["-j1", "-DwarningAsError=true", "-R", work.toString,
                "-o", (file.withExtension "olean").toString, file.toString]
  let env := #[("LEAN_PATH", some work.toString)]
  if mathlib then
    run {cmd := (lean.withFileName "lake").toString, cwd := some ".out/upstream/mathlib4",
         args := #["env", lean.toString] ++ args, env}
  else run {cmd := lean.toString, cwd := some work, args, env}

private def exportSource (log : String) : IO String := do
  let [line] := (log.splitOn "\n").filter (·.startsWith "omega-source ")
    | throw <| IO.userError "expected one elaborated Omega module"
  IO.ofExcept (Json.parse (line.dropPrefix "omega-source ").toString >>= Json.getStr?)

private def route (root work : FilePath) (receiver name source : String)
    (target := "missing") : IO Json := do
  let dir := work / name
  IO.FS.createDir dir
  -- Preserve the original file names, which contribute to Psi identity.
  let file := if target == "missing" then "proof.omg" else "main.omg"
  let path := dir / file
  IO.FS.writeFile path (source ++ (← IO.FS.readFile "receiver/envelope.omg"))
  let compiler := root / ".omega"
  discard <| run {
    cmd := (compiler / "target/debug/omega").toString, cwd := some dir
    env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
    args := #["--emit-psi", "proof.psi", file] }
  let certify := fun args => run {cmd := receiver, cwd := some dir, args := #[target] ++ args}
  let cert := target ++ ".certificate"
  discard <| certify #["extract", "proof.psi", cert]
  discard <| certify #["verify", cert]
  IO.print (← certify #["controls", cert])
  let terms ← certify #["terms", cert]
  let rows ← IO.ofExcept (Json.parse terms >>= Json.getArr?)
  IO.FS.writeFile (dir / "terms.json") terms
  let bytes := (← (dir / cert).metadata).byteSize
  IO.println s!"{name} {rows.size} definitions, {bytes} certificate bytes"
  if target != "missing" then
    let full ← run {cmd := receiver, cwd := some dir, args := #["module", "proof.psi"]}
    let allRows ← IO.ofExcept (Json.parse full >>= Json.getArr?)
    let expected := if target == "impossible" then 2 else 1
    unless rows.size == expected && allRows.take expected == rows do
      throw <| IO.userError s!"the {target} certificate differs from its module prefix"
    IO.FS.writeFile (dir / "certificate.json") terms
    IO.FS.writeFile (dir / "terms.json") full
    IO.FS.writeFile (dir / "source.omg") source
    return Json.mkObj [
      ("target", .str target), ("definitions", toJson allRows.size),
      ("source_sha256", ← digest (dir / "source.omg")), ("psi_sha256", ← digest (dir / "proof.psi")),
      ("psi_bytes", toJson (← (dir / "proof.psi").metadata).byteSize.toNat),
      ("certificate_bytes", toJson bytes.toNat), ("certificate_sha256", ← digest (dir / cert)),
      ("terms_sha256", ← digest (dir / "terms.json"))]
  return Json.mkObj [
    ("source_bytes", toJson source.utf8ByteSize), ("reachable_definitions", toJson rows.size),
    ("certificate_bytes", toJson bytes.toNat), ("certificate_sha256", ← digest (dir / cert)),
    ("files", Json.mkObj [("proof.omg", ← digest path), ("proof.psi", ← digest (dir / "proof.psi")),
                         ("terms.json", ← digest (dir / "terms.json"))])]

private def split (text marker : String) : IO (String × String) := do
  let [a, b] := text.splitOn marker | throw <| IO.userError s!"expected a single {marker}"
  return (a, b)

/-- Eliminate every proof body before handing the interfaces to Lean. -/
private def headers (source : String) : IO String := do
  let mut result := #[]
  for group in source.splitOn ";" do
    let lines := (group.splitOn "\n").filter fun l => !l.startsWith "//"
    let text := (String.intercalate "\n" lines).trimAscii.toString
    if text.startsWith "let " || text.startsWith "public let " then
      let (header, _) ← split text " ="
      result := result.push (header ++ " =")
  return String.intercalate "\n\n" result.toList

private def productControls (root work : FilePath) (source : String) : IO Unit := do
  let compiler := root / ".omega"
  for (name, step, wrong) in [
      ("at_index", "growth(i, chosen)", "bound(i, chosen)"),
      ("product_nonzero", "closed, unit_nz,", "closed, bottom,")] do
    let dir := work / s!"invalid_{name}"
    IO.FS.createDir dir
    let (before, after) ← split source step
    IO.FS.writeFile (dir / "proof.omg") (before ++ wrong ++ after)
    let out ← IO.Process.output {
      cmd := (compiler / "target/debug/omega").toString, cwd := some dir
      env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
      args := #["--check", "proof.omg"] }
    let log := out.stdout ++ out.stderr
    unless out.exitCode != 0 && log.contains s!"declaration `{name}`" && log.contains "TypeMismatch" do
      throw <| IO.userError s!"expected Omega to refuse altered {name} evidence\n{log}"
    IO.println s!"Omega rejected the changed {name} evidence."

private def productCaller (bridge reflection : FilePath) : IO String := do
  let adapter ← IO.FS.readFile (reflection / "factors/Factors.lean")
  let (finite, factors) ← split adapter "theorem factors "
  let (start, finish) ← split finite "Transported.product_nonzero"
  let original ← IO.FS.readFile (reflection / "Primitive.lean")
  let (_, old) ← split original "theorem factors "
  let (signature, _) ← split factors ":= by"
  unless old.startsWith (signature ++ ":= by") do throw <| IO.userError "changed factors statement"
  let marker := "/-- Right-half-plane"
  let (_, strip) ← split old marker
  let (controls, _) ← split (← IO.FS.readFile (reflection / "factors/Controls.lean")) "-- Inspect bodies"
  let mut caller ← IO.FS.readFile (bridge / "examples/ReceiveProduct.lean")
  for (tag, text) in [("authored", start ++ "@Euler.productNonzero" ++ finish),
      ("restored", adapter), ("strip", marker ++ strip), ("counterexamples", controls)] do
    let (before, after) ← split caller ("-- @" ++ tag)
    caller := before ++ text ++ after
  return caller

private def product (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  let reflection := root / "landmarks/riemann/reflection"
  let factors := reflection / "factors"
  IO.FS.writeFile (work / "headers.txt") (← headers (← IO.FS.readFile (factors / "product.omg")))
  discard <| compile work (factors / "Euler.lean")
  discard <| compile work (bridge / "examples/FiniteProduct.lean")
  let source ← exportSource (← compile work (bridge / "examples/ExportProduct.lean"))
  productControls root work source
  let proof ← route root work receiver "product" source "impossible"
  let earlier ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/euler.json")))
  let mixed := (earlier.getObjValD "routes").getObjValD "from_lean"
  unless proof.getObjValD "source_sha256" == mixed.getObjValD "module_sha256" &&
      proof.getObjValD "certificate_sha256" == mixed.getObjValD "certificate_sha256" do
    throw <| IO.userError "changed source or single-factor certificate relative to the mixed route"
  let primitive ← route root work receiver "reflection"
    (← IO.FS.readFile (reflection / "primitive.omg")) "reflect_zero"
  IO.FS.writeFile (work / "Compare.lean") ((← IO.FS.readFile (bridge / "Compare.lean")) ++ "\n" ++
    (← IO.FS.readFile (bridge / "CompareAuthored.lean")))
  discard <| compile work (work / "Compare.lean")
  let caller := work / "ReceiveProduct.lean"
  IO.FS.writeFile caller (← productCaller bridge reflection)
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Euler.lean")),
    ("product_sha256", ← digest (work / "FiniteProduct.lean")),
    ("module", proof), ("reflection", primitive), ("caller_sha256", ← digest caller)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/product.json")))
    unless report == baseline do throw <| IO.userError s!"changed product evidence in {work}"
    IO.println "The complete product and reflection proofs match the recorded hashes."

def main (args : List String) : IO Unit := do
  unless args.all (["--product", "--check"].contains ·) && args.eraseDups == args do
    throw <| IO.userError "usage: lean --run tools/correspondence/Roundtrip.lean [--product] [--check]"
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

  for name in ["Extract", "Lift", "Receive"] do
    discard <| compile work (bridge / s!"{name}.lean")
  if args.contains "--product" then
    return ← product root bridge work receiver omega mathlib (args.contains "--check")
  discard <| compile work (bridge / "Compare.lean")
  discard <| compile work "lean/Cantor.lean" true
  let source ← exportSource (← compile work (bridge / "examples/ExportCantor.lean") true)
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
