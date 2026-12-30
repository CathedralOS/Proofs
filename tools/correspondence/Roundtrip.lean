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

private def exportSource (log : String) (tag := "omega-source ") : IO String := do
  let [line] := (log.splitOn "\n").filter (·.startsWith tag)
    | throw <| IO.userError s!"expected one elaborated Omega module tagged {tag}"
  IO.ofExcept (Json.parse (line.dropPrefix tag).toString >>= Json.getStr?)

private def emit (root dir : FilePath) (file source : String) : IO Unit := do
  IO.FS.createDir dir
  IO.FS.writeFile (dir / file) (source ++ (← IO.FS.readFile "receiver/envelope.omg"))
  let compiler := root / ".omega"
  discard <| run {
    cmd := (compiler / "target/debug/omega").toString, cwd := some dir
    env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
    args := #["--emit-psi", "proof.psi", file] }

/-- Replay all declarations independently of any named certificate. -/
private def replayModule (dir : FilePath) (receiver source : String) : IO (Array Json × Json) := do
  let full ← run {cmd := receiver, cwd := some dir, args := #["module", "proof.psi"]}
  let rows ← IO.ofExcept (Json.parse full >>= Json.getArr?)
  IO.FS.writeFile (dir / "terms.json") full
  IO.FS.writeFile (dir / "source.omg") source
  return (rows, Json.mkObj [
    ("definitions", toJson rows.size), ("source_sha256", ← digest (dir / "source.omg")),
    ("psi_sha256", ← digest (dir / "proof.psi")),
    ("psi_bytes", toJson (← (dir / "proof.psi").metadata).byteSize.toNat),
    ("terms_sha256", ← digest (dir / "terms.json"))])

private def route (root work : FilePath) (receiver name source : String)
    (target := "missing") (expected := 1) : IO Json := do
  let dir := work / name
  -- Preserve the original file names, which contribute to Psi identity.
  let file := if target == "missing" then "proof.omg" else "main.omg"
  emit root dir file source
  let certify := fun args => run {cmd := receiver, cwd := some dir, args := #[target] ++ args}
  let cert := target ++ ".certificate"
  discard <| certify #["extract", "proof.psi", cert]
  discard <| certify #["verify", cert]
  IO.print (← certify #["controls", cert])
  let terms ← certify #["terms", cert]
  let rows ← IO.ofExcept (Json.parse terms >>= Json.getArr?)
  let bytes := (← (dir / cert).metadata).byteSize
  IO.println s!"{name} {rows.size} definitions, {bytes} certificate bytes"
  if target != "missing" then
    let (allRows, report) ← replayModule dir receiver source
    unless rows.size == expected && allRows.take expected == rows do
      throw <| IO.userError s!"the {target} certificate differs from its module prefix"
    IO.FS.writeFile (dir / "certificate.json") terms
    let report := report.setObjVal! "target" (.str target)
    let report := report.setObjVal! "certificate_bytes" (toJson bytes.toNat)
    return report.setObjVal! "certificate_sha256" (← digest (dir / cert))
  IO.FS.writeFile (dir / "terms.json") terms
  return Json.mkObj [
    ("source_bytes", toJson source.utf8ByteSize), ("reachable_definitions", toJson rows.size),
    ("certificate_bytes", toJson bytes.toNat), ("certificate_sha256", ← digest (dir / cert)),
    ("files", Json.mkObj [("proof.omg", ← digest (dir / file)), ("proof.psi", ← digest (dir / "proof.psi")),
                         ("terms.json", ← digest (dir / "terms.json"))])]

private def split (text marker : String) : IO (String × String) := do
  let [a, b] := text.splitOn marker | throw <| IO.userError s!"expected a single {marker}"
  return (a, b)

/-- Each cold run owns a fresh directory. The only shared file is an
atomically replaced run number, published after checking the whole batch. -/
private def interfaceKey (app : FilePath) (omega : String) (cases : List (String × String × Bool)) :
    IO String := do
  let files ← ["build.omg", "main.omg", "syntax.omg", "headers.sha256"].mapM fun (name : String) =>
    IO.FS.readFile (app / name)
  IO.FS.withTempFile fun handle path => do
    handle.putStr (toJson (omega, files, cases)).compress
    handle.flush
    IO.ofExcept (← digest path).getStr?

/-- Run corruptions before publishing a fresh batch. Cached files
    visible to other callers are never changed by these tests. -/
private def checkInterfaceControls (inputs outputs : FilePath) (validate : IO Unit) : IO Unit := do
  let cases := [(inputs / "gap.stdin", "changed interface input gap"),
    (outputs / "composed.stdout", "unexpected interface for composed"),
    (outputs / "gap.stdout", "changed proof interfaces"),
    (outputs / "results.tsv", "unexpected interface extraction result")]
  for (file, reason) in cases do
    let original ← IO.FS.readFile file
    IO.FS.writeFile file (original ++ "changed\n")
    let refused ← try
      validate
      pure false
    catch e =>
      if !(e.toString.contains reason) then throw e
      pure true
    finally
      IO.FS.writeFile file original
    unless refused do throw <| IO.userError s!"accepted changed {file}"
  let results := outputs / "results.tsv"
  let aside := outputs / "held.tsv"
  IO.FS.rename results aside
  let missing ← try
    validate
    pure false
  catch e =>
    let .noFileOrDirectory file _ _ := e | throw e
    unless file == results.toString do throw e
    pure true
  finally
    IO.FS.rename aside results
  unless missing do throw <| IO.userError "accepted missing guest statuses"
  validate
  IO.println "Refused four modified files and a missing status report."

private def interfaces (root : FilePath) (omega : String) (fresh : Bool) : IO FilePath := do
  let proof := root / "landmarks"
  let modules := [("cancel", "riemann/inequality/ramification/images/cancel.omg"),
    ("charge", "riemann/inequality/ramification/prices/charge.omg"),
    ("eliminate", "riemann/inequality/ramification/colength/eliminate.omg"),
    ("frame", "riemann/inequality/ramification/frames/frame.omg"),
    ("gap", "riemann/inequality/ramification/stabilizer/gap.omg"),
    ("height", "riemann/inequality/covolume/height.omg"), ("insert", "riemann/reflection/factors/induction/insert.omg"),
    ("mean", "poincare/secants/mean.omg"),
    ("product", "riemann/reflection/factors/product.omg"),
    ("restrict", "riemann/inequality/ramification/symmetric/restrict.omg")]
  let samples ← modules.mapM fun (name, file) => do
    pure (name, ← IO.FS.readFile (proof / file), true)
  let foundation := "use {omega}/language/core/foundation.omg as proof;\n"
  let first := "let give(P: |proof|::Strict<0>, p: P): P ="
  let second := "public let recover(P: |proof|::Strict<0>, p: P): P ="
  let comment := "// ignored; let fake(P: |proof|::Strict<0>): P = secret;\n"
  let direct := foundation ++ first ++ " p;\n"
  let controls := [("direct", direct ++ second ++ " p;\n", true),
    ("composed", direct ++ comment ++ second ++ " give(P, p);", true)]
  let bad := [("empty", foundation), ("no_import", first ++ " p;\n"),
    ("assignment", foundation ++ first ++ " p = p;\n"),
    ("omitted", foundation ++ (first.dropEnd 2).toString ++ " p;\n"),
    ("blank", foundation ++ first ++ " ;\n"), ("truncated", direct ++ second ++ " p"),
    ("unbalanced", direct ++ second ++ " give(P, p;\n"),
    ("embedded", direct ++ second ++ " // pretend;\n p;\n"),
    ("unknown", direct ++ "axiom hidden;\n"), ("cr", direct ++ "\r"),
    ("nul", direct ++ String.singleton (Char.ofNat 0)),
    ("oversize", direct ++ "//" ++ String.ofList (List.replicate 16384 'a'))]
  let cases := samples ++ controls ++ bad.map fun (n, s) => (n, s, false)
  let app := root / "tools/correspondence/interfaces"
  let cache := root / ".out/interfaces"
  let index := cache / (← interfaceKey app omega cases)
  let reuse := !fresh && (← index.pathExists)
  let id ← if reuse then do
      let some n := (← IO.FS.readFile index).toNat? | throw <| IO.userError "invalid interface cache index"
      pure n
    else IO.monoNanosNow
  let work := cache / toString id
  let inputs := work / "sources"
  let outputs := work / "headers"
  if !reuse then
    IO.FS.createDirAll cache
    IO.FS.createDir work
    IO.FS.createDir inputs
    for (name, source, _) in cases do
      IO.FS.writeFile (inputs / (name ++ ".stdin")) source
    IO.println s!"Extracting Omega interfaces in {work}"
    (← IO.getStdout).flush
    let compiler := root / ".omega"
    discard <| run {
      cmd := (compiler / "target/debug/omega").toString, cwd := some app
      env := #[("OMEGA_LIBRARY_ROOT", some (compiler / "source/library").toString)]
      args := #["run", "--inputs", inputs.toString, "--outputs", outputs.toString, "build.omg"] }
  else
    IO.println s!"Rechecking cached Omega interfaces in {work}"
  let validate : IO Unit := do
    -- A malformed final declaration can leave an earlier valid header on
    -- stdout. Check all guest return codes before consuming any output.
    let status := cases.toArray.map fun (name, _, accepted) =>
      name ++ if accepted then "\treturn\t" else "\texit\t65"
    unless (← IO.FS.lines (outputs / "results.tsv")) ==
        (#["case\ttermination\tdetail"] ++ status.qsortOrd) do
      throw <| IO.userError s!"unexpected interface extraction result in {outputs}"
    for (name, source, _) in cases do
      unless (← IO.FS.readFile (inputs / (name ++ ".stdin"))) == source do
        throw <| IO.userError s!"changed interface input {name}"
    for (name, _, _) in controls do
      unless (← IO.FS.readFile (outputs / (name ++ ".stdout"))) == first ++ "\n\n" ++ second do
        throw <| IO.userError s!"unexpected interface for {name}"
    let hashes ← modules.mapM fun (name, _) => do
      let file := name ++ ".stdout"
      return (← IO.ofExcept (← digest (outputs / file)).getStr?) ++ "  " ++ file
    unless hashes.toArray == (← IO.FS.lines "tools/correspondence/interfaces/headers.sha256") do
      throw <| IO.userError "changed proof interfaces"
  validate
  if !reuse then checkInterfaceControls inputs outputs validate
  IO.println s!"{modules.length} interfaces match the original bytes. Both controls and {bad.length} refusals passed."

  unless reuse do
    IO.FS.writeFile (work / "validated") (toString id)
    IO.FS.rename (work / "validated") index
  return outputs

private def omegaControls (root work : FilePath) (source : String)
    (mutations : List (String × String × String)) : IO Unit := do
  let compiler := root / ".omega"
  for ((name, step, wrong), i) in mutations.zipIdx do
    let dir := work / s!"invalid_{name}_{i}"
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

/-- Replay one proof module. Require both complete modules to agree
and the native bytes to match the three original landmark receipts. -/
private def replayEquivalent (root work dir : FilePath) (receiver stem source : String) (expected : Nat)
    (termsFile : String := "proof.json") :
    IO (Json × Json) := do
  let original ← IO.FS.readFile (dir / (stem ++ ".omg"))
  emit root (work / "from_lean") "main.omg" source
  let (rows, lifted) ← replayModule (work / "from_lean") receiver source
  emit root (work / "native") "main.omg" original
  let (reference, native) ← replayModule (work / "native") receiver original
  unless rows == reference && rows.size == expected do throw <| IO.userError s!"different {stem} proofs"
  let receipt := String.intercalate "\n" [
    (← IO.ofExcept (← digest (work / "native/main.omg")).getStr?) ++ "  main.omg",
    (← IO.ofExcept (native.getObjValAs? String "psi_sha256")) ++ "  proof.psi",
    (← IO.ofExcept (native.getObjValAs? String "terms_sha256")) ++ "  " ++ termsFile, ""]
  unless receipt == (← IO.FS.readFile (dir / "artifacts.sha256")) do
    throw <| IO.userError s!"changed {stem} receipts"
  return (native, lifted)

private def productCaller (bridge reflection : FilePath) : IO String := do
  -- Keep the recorded reflection benchmark unchanged. Replace just its
  -- product-induction argument for this stronger correspondence check.
  let (a, b) ← split (← IO.FS.readFile (reflection / "factors/Factors.lean"))
    "(fun f P closed unit each => Finset.prod_induction f P closed unit each)"
  let adapter := a ++ "(productInduction S)" ++ b
  let law ← IO.FS.readFile (reflection / "factors/induction/Finset.lean")
  let (before, after) ← split law "Transported.product_induction"
  let handwritten := before ++ "@Euler.productInduction" ++ after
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
  for (tag, text) in [("authored", handwritten ++ "\n" ++ start ++ "@Euler.productNonzero" ++ finish),
      ("restored", law ++ "\n" ++ adapter), ("strip", marker ++ strip), ("counterexamples", controls)] do
    let (before, after) ← split caller ("-- @" ++ tag)
    caller := before ++ text ++ after
  return caller

private def product (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Json := do
  let reflection := root / "landmarks/riemann/reflection"
  let factors := reflection / "factors"
  discard <| compile work (factors / "Euler.lean")
  discard <| compile work (bridge / "examples/FiniteProduct.lean")
  discard <| compile work (factors / "induction/ProductInduction.lean")
  let log ← compile work (bridge / "examples/ExportProduct.lean")
  let induction ← exportSource log "insert-source "
  omegaControls root work induction [
    ("insert_step", "insert_product(f, i, s, absent)", "insert_product(f, i, s, chosen)"),
    ("insert_step", "each(i, chosen), prior", "prior, each(i, chosen)"),
    ("product_induction", "empty_product(f), unit", "empty_product(f), each")]
  IO.FS.createDir (work / "induction")
  let (native, lifted) ← replayEquivalent root (work / "induction") (factors / "induction")
    receiver "insert" induction 2
  let source ← exportSource log
  omegaControls root work source [
    ("at_index", "growth(i, chosen)", "bound(i, chosen)"),
    ("product_nonzero", "closed, unit_nz,", "closed, bottom,")]
  let proof ← route root work receiver "product" source "impossible" 2
  let earlier ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/euler.json")))
  let mixed := (earlier.getObjValD "routes").getObjValD "from_lean"
  unless proof.getObjValD "source_sha256" == mixed.getObjValD "module_sha256" &&
      proof.getObjValD "certificate_sha256" == mixed.getObjValD "certificate_sha256" do
    throw <| IO.userError "changed source or single-factor certificate relative to the Euler comparison"
  let primitive ← route root work receiver "reflection"
    (← IO.FS.readFile (reflection / "primitive.omg")) "reflect_zero"
  let caller := work / "ReceiveProduct.lean"
  IO.FS.writeFile caller (← productCaller bridge reflection)
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Euler.lean")),
    ("product_sha256", ← digest (work / "FiniteProduct.lean")),
    ("induction", Json.mkObj [
      ("reference_sha256", ← digest (work / "ProductInduction.lean")),
      ("export_sha256", ← digest (work / "ExportProduct.lean")),
      ("native", native), ("from_lean", lifted)]),
    ("module", proof), ("reflection", primitive), ("caller_sha256", ← digest caller)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (bridge / "examples/product.json")))
    unless report == baseline do throw <| IO.userError s!"changed product evidence in {work}"
    IO.println "The complete product and reflection proofs match the recorded hashes."
  return report

private def factorCost (report : Json) (canonical : String) (names : List String) : IO Json := do
  let (proof, _) ← split canonical "\n\nlet factor<"
  return Json.mkObj [
    ("definitions", toJson names), ("canonical_prefix_bytes", toJson (proof.utf8ByteSize + 1)),
    ("certificate_bytes", report.getObjValD "certificate_bytes"),
    ("certificate_sha256", report.getObjValD "certificate_sha256"),
    ("module_sha256", report.getObjValD "source_sha256"),
    ("psi_bytes", report.getObjValD "psi_bytes"), ("psi_sha256", report.getObjValD "psi_sha256"),
    ("terms_sha256", report.getObjValD "terms_sha256")]

/-- Native Omega → Lean → Omega, with and without expanding cancellation.
Compare against the independent handwritten proof in the product run. -/
private def euler (root bridge work : FilePath) (receiver : String) (handwritten : Json)
    (check : Bool) : IO Unit := do
  let examples := bridge / "examples"
  let factors := root / "landmarks/riemann/reflection/factors"
  let native ← route root work receiver "native" (← IO.FS.readFile (factors / "product.omg"))
    "impossible" 3
  IO.FS.writeBinFile (work / "terms.json") (← IO.FS.readBinFile (work / "native/terms.json"))
  discard <| compile work (factors / "Cancel.lean")
  IO.print (← compile work (examples / "ReceiveEuler.lean"))
  let log ← compile work (examples / "ExportEuler.lean")
  let canonical ← exportSource log "native-source "
  let source ← exportSource log
  -- Even the rendering used only to count bytes must reproduce the original terms.
  emit root (work / "canonical") "main.omg" canonical
  let (_, reexport) ← replayModule (work / "canonical") receiver canonical
  unless reexport.getObjValD "terms_sha256" == native.getObjValD "terms_sha256" do
    throw <| IO.userError "changed native proof during re-export"
  let reduced ← route root work receiver "inlined" source "impossible" 2
  IO.print (← compile work (examples / "ReceiveReduced.lean"))
  let terms := fun (name : String) => do
    IO.ofExcept (Json.parse (← IO.FS.readFile (work / name / "terms.json")) >>= Json.getArr?)
  let a ← terms "inlined"
  let b ← terms "product"
  -- All saved rows and fields must agree except the second proof body.
  unless a.size == 5 && b.size == 5 && a != b &&
      a.set! 1 (a[1]!.setObjVal! "body" (b[1]!.getObjValD "body")) == b do
    throw <| IO.userError "expected only the cancellation chain in impossible to differ"
  let lifted := handwritten.getObjValD "module"
  let certs := [native, reduced, lifted].map (·.getObjValD "certificate_sha256")
  unless certs.eraseDups.length == 3 do throw <| IO.userError "expected three distinct certificates"
  let names := ["separate", "impossible"]
  let report := Json.mkObj [
    ("omega", handwritten.getObjValD "omega"), ("lean", .str githash),
    ("mathlib", handwritten.getObjValD "mathlib"),
    ("reference_sha256", handwritten.getObjValD "reference_sha256"),
    ("routes", Json.mkObj [
      ("native", ← factorCost native canonical ["separate", "cancel", "impossible"]),
      ("inlined", ← factorCost reduced source names),
      ("from_lean", ← factorCost lifted (← IO.FS.readFile (work / "product/source.omg")) names)]),
    ("caller_sha256", handwritten.getObjValD "caller_sha256"),
    ("reexport_sha256", ← digest (work / "ExportEuler.lean")),
    ("comparison_sha256", ← digest (work / "ReceiveReduced.lean"))]
  IO.FS.writeFile (work / "euler.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "euler.json")))
    unless report == baseline do throw <| IO.userError s!"changed Euler proof costs in {work}"
    IO.println "All three Euler-factor proofs match the recorded sizes and hashes."

private def heightCost (volume exampleDir : FilePath) (grh : String) : IO String := do
  let imports := [
    "Data.Finsupp.Encodable", "Algebra.Polynomial.Basis", "FieldTheory.IsAlgClosed.Classification",
    "Analysis.Complex.Cardinality", "Data.Nat.Factorization.Basic", "Analysis.Complex.Polynomial.Basic",
    "NumberTheory.NumberField.Basic", "RingTheory.Norm.Transitivity", "Analysis.CStarAlgebra.Matrix",
    "LinearAlgebra.Dimension.Constructions"]
  let covers ← run {
    cmd := "git", cwd := some ".out/upstream/grh-lean",
    args := #["cat-file", "blob", grh ++ ":grh/src/Lib/General/Geometry/GaloisCovers.lean"]}
  let embeddings := String.intercalate "\n" (((covers.splitOn "\n").drop 54).take 45)
  let valuation ← ["Orbit", "Formula", "Heights"].mapM fun name =>
    IO.FS.readFile (volume / s!"{name}.lean")
  -- The rest of Costs requires the separate field construction.
  let (cost, _) ← split (← IO.FS.readFile (volume / "Costs.lean")) "variable [Construction.Fields]"
  return String.intercalate "\n" (imports.map ("import Mathlib." ++ ·) ++ [embeddings] ++ valuation ++
    [cost, "end Inequality.Covolume\nend", ← IO.FS.readFile (exampleDir / "Determinant.lean")])

private def height (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  let examples := bridge / "examples/height"
  let volume := root / "landmarks/riemann/inequality/covolume"
  let reports := root / "landmarks/riemann/criterion/reports"
  let analytic ← IO.ofExcept (Json.parse (← IO.FS.readFile (reports / "analytic.json")))
  let grh ← IO.ofExcept (analytic.getObjValAs? String "grh_commit")
  let original ← IO.FS.readFile (volume / "height.omg")
  let recovery ← IO.FS.readFile (examples / "Recovery.lean")
  let (_, body) ← split recovery "import Init.Prelude\n"
  let renamed := ((body.replace "Determinant" "Renamed").replace "twisted" "changedForm").replace
    "subtotal" "charge"
  IO.FS.writeFile (work / "Recovery.lean") (recovery ++ renamed)
  discard <| compile work (work / "Recovery.lean")
  let source ← exportSource (← compile work (examples / "ExportHeight.lean"))
  omegaControls root work source [
    ("recover_height", "cancels, twisted)", "change, twisted)"),
    ("recover_height", "price, integral)", "integral, price)"),
    ("recover_height", "index), volume), change,", "index), volume), cancels,")]
  let replay := fun name text => do
    let dir := work / (name : String)
    emit root dir "main.omg" text
    replayModule dir receiver text
  let (rows, lifted) ← replay "from_lean" source
  let (reference, native) ← replay "native" original
  let prior ← IO.ofExcept (Json.parse (← IO.FS.readFile (reports / "covolume.json")))
  let target := "landmarks/riemann/inequality/covolume/height.omg"
  let recorded := (prior.getObjValD "covolume").getObjValD target
  let proofs ← IO.ofExcept (prior.getObjValAs? (List String) "omega_translations")
  unless prior.getObjValD "root" == .str "Criterion.fromCovolume" &&
      proofs.contains "Transported.recover_height" && reference == rows && rows.size == 1 &&
      ["source_sha256", "psi_sha256", "psi_bytes"].all
        (fun key => recorded.getObjValD key == native.getObjValD key) do
    throw <| IO.userError "changed proof or dependencies in the covolume argument"
  IO.print (← compile work (examples / "ReceiveHeight.lean"))
  let background := work / "HeightCost.lean"
  IO.FS.writeFile background (← heightCost volume examples grh)
  discard <| compile work background true
  let caller ← IO.FS.readFile (examples / "Challenge.lean")
  let (before, after) ← split caller "@Determinant.recover"
  let challenge := work / "Challenge.lean"
  IO.FS.writeFile challenge (String.intercalate "\n" [
    "import HeightCost", "import ReceiveHeight", caller.replace "HeightTrial" "Authored",
    (before ++ "@Saved.recovered" ++ after).replace "HeightTrial" "Restored",
    ← IO.FS.readFile (examples / "Dependencies.lean")])
  IO.print (← compile work challenge true)
  discard <| compile work (examples / "ChangedCosts.lean") true
  IO.println "Lean refused omitting the denominator and halving the index cost."
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib), ("grh", .str grh),
    ("reference_sha256", ← digest (examples / "Recovery.lean")),
    ("generated_sha256", Json.mkObj [("HeightCost", ← digest background), ("Challenge", ← digest challenge)]),
    ("checks_sha256", Json.mkObj [
      ("ExportHeight", ← digest (work / "ExportHeight.lean")),
      ("ReceiveHeight", ← digest (work / "ReceiveHeight.lean")),
      ("ChangedCosts", ← digest (work / "ChangedCosts.lean"))]),
    ("native", native), ("from_lean", lifted)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "report.json")))
    unless report == baseline do throw <| IO.userError s!"changed determinant evidence in {work}"
    IO.println "Both determinant proofs and the two-loss challenge match the recorded hashes."

/-- Compile the actual consumer files in dependency order. The comparison
imports the receiver for this module. Only Mathlib and preceding files may
supply other dependencies. Preserve all bodies and the Mathlib imports. -/
private def consumerSource (dir tests : FilePath) (comparison reader : String)
    (modules : List String) : IO String := do
  let mut imports := ["import " ++ comparison]
  let mut available := ["import " ++ reader]
  let mut proofs := []
  for name in modules do
    let lines := (← IO.FS.readFile (dir / s!"{name}.lean")).splitOn "\n"
    for line in lines.filter (·.startsWith "import ") do
      if line.startsWith "import Mathlib." then imports := imports ++ [line]
      else unless available.contains line do
        throw <| IO.userError s!"unexpected dependency in {name}: {line}"
    proofs := proofs ++ lines.filter (fun line => !line.startsWith "import ")
    available := ("import " ++ name) :: available
  return String.intercalate "\n" (imports ++ proofs ++ [← IO.FS.readFile tests])

private def gap (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  let dir := root / "landmarks/riemann/inequality/ramification/stabilizer"
  let examples := bridge / "examples/gap"
  discard <| compile work (bridge / "Callback.lean")
  discard <| compile work (examples / "Gap.lean")
  let source ← exportSource (← compile work (examples / "ExportGap.lean"))
  omegaControls root work source [
    ("conjugate_gap", "grow(i, quotient(i), big)", "grow(i, scale(i), big)"),
    ("small_multiple", "chain, grow, small, exclude", "chain, grow, exclude, small")]
  let (native, lifted) ← replayEquivalent root work dir receiver "gap" source 2
  IO.FS.writeBinFile (work / "gap.json") (← IO.FS.readBinFile (work / "from_lean/terms.json"))
  IO.print (← compile work (dir / "ReceiveGap.lean"))
  IO.print (← compile work (examples / "CheckGap.lean"))
  let caller := work / "Trial.lean"
  IO.FS.writeFile caller (← consumerSource dir (examples / "TraceChecks.lean") "CheckGap" "ReceiveGap"
    ["UnitaryTrace", "TraceTest", "Sharpness"])
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Gap.lean")),
    ("export_sha256", ← digest (work / "ExportGap.lean")),
    ("comparison_sha256", ← digest (work / "CheckGap.lean")),
    ("caller_sha256", ← digest caller), ("native", native), ("from_lean", lifted)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "report.json")))
    unless report == baseline do throw <| IO.userError s!"changed conjugate proof in {work}"
    IO.println "The callback, both recovered declarations and the trace caller match the recorded run."

/-- Preserve both mathematical consumers. Supply their Mathlib imports
directly, omitting the unrelated number field construction. -/
private def helperCallers (dir examples : FilePath) : IO String := do
  let (_, image) ← split (← IO.FS.readFile (dir / "images/ImageBound.lean"))
    "import ReceiveCancel\nimport QuotientSize\n"
  let (_, frame) ← split (← IO.FS.readFile (dir / "frames/Gram.lean"))
    "import ReceiveFrame\nimport NormImage\nimport HouseBounds\n"
  let (comparison, _) ← split frame "def Small "
  let (imports, rest) ← split (← IO.FS.readFile (examples / "Consumers.lean")) "-- @images"
  let (between, tests) ← split rest "-- @frames"
  return imports ++ image ++ between ++ comparison ++ "end Inequality.Ramification.Frames\nend\n" ++ tests

private def helpers (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  let dir := root / "landmarks/riemann/inequality/ramification"
  let examples := bridge / "examples/helpers"
  discard <| compile work (bridge / "Callback.lean")
  discard <| compile work (examples / "Local.lean")
  let log ← compile work (examples / "ExportLocal.lean")
  let replay := fun (stem folder reader : String) mutations => do
    let source ← exportSource log (stem ++ "-source ")
    let pair := work / stem
    IO.FS.createDir pair
    omegaControls root pair source mutations
    let (native, lifted) ← replayEquivalent root pair (dir / folder) receiver stem source 2
    IO.FS.writeBinFile (work / (stem ++ ".json")) (← IO.FS.readBinFile (pair / "from_lean/terms.json"))
    IO.print (← compile work (dir / folder / reader))
    return Json.mkObj [("native", native), ("from_lean", lifted), ("reader_sha256", ← digest (work / reader))]
  let image ← replay "cancel" "images" "ReceiveCancel.lean" [
    ("observe", "push(u, y)", "push(y, u)"),
    ("recover_image", "neutral, v, z, hz", "neutral, v, z, hy")]
  let frame ← replay "frame" "frames" "ReceiveFrame.lean" [
    ("gram_right", "flip(a, c)", "flip(c, a)"),
    ("replace_frame", "assoc, flip, b, c", "assoc, flip, b, a")]
  IO.print (← compile work (examples / "CheckLocal.lean"))
  let caller := work / "Trial.lean"
  IO.FS.writeFile caller (← helperCallers dir examples)
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Local.lean")),
    ("export_sha256", ← digest (work / "ExportLocal.lean")),
    ("comparison_sha256", ← digest (work / "CheckLocal.lean")),
    ("caller_sha256", ← digest caller), ("image", image), ("frame", frame)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "report.json")))
    unless report == baseline do throw <| IO.userError s!"changed local helper evidence in {work}"
    IO.println "Both local proofs, four recovered declarations and both consumers match the recorded run."

/-- Replay a single abstract law and compile a concrete mathematical use of it. -/
private structure Challenge where
  folder : String
  stem : String
  title : String
  parent : String := "riemann/inequality/ramification"
  reference : String := "Inequality.Ramification.Reference"
  count : Nat := 1
  termsFile : String := "proof.json"

private def checkLaw (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) (spec : Challenge) (mutations : List (String × String × String))
    (application : FilePath → FilePath → IO String) : IO Unit := do
  let folder := spec.folder
  let title := spec.title
  let stem := spec.stem
  let dir := root / "landmarks" / spec.parent / folder
  let examples := bridge / "examples" / folder
  let reader := dir / s!"Receive{title}.lean"
  let exporter := examples / s!"Export{title}.lean"
  -- Elaboration of the challenge must precede any import of the saved declaration.
  let (proof, _) ← split (← IO.FS.readFile reader) s!"open Lean {spec.reference} in"
  let challenge := work / s!"{title}.lean"
  IO.FS.writeFile challenge proof
  discard <| compile work challenge
  let source ← exportSource (← compile work exporter)
  let (native, lifted) ← replayEquivalent root work dir receiver stem source spec.count spec.termsFile
  omegaControls root work source mutations
  IO.FS.writeBinFile (work / s!"{stem}.json") (← IO.FS.readBinFile (work / "from_lean/terms.json"))
  IO.print (← compile work reader)
  let caller := work / "Trial.lean"
  IO.FS.writeFile caller (← application dir examples)
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest challenge), ("export_sha256", ← digest (work / s!"Export{title}.lean")),
    ("reader_sha256", ← digest (work / s!"Receive{title}.lean")), ("caller_sha256", ← digest caller),
    ("native", native), ("from_lean", lifted)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "report.json")))
    unless report == baseline do throw <| IO.userError s!"changed {folder} evidence in {work}"

/-- Challenge the actual caller, including its dependency on the recovered proof.
A handwritten replacement of exactly the same type must fail this check. -/
private def requireSaved (work : FilePath) (caller checks saved replacement : String) : IO String := do
  let (start, rest) ← split caller saved
  let bypass := work / "Bypass.lean"
  IO.FS.writeFile bypass (start ++ replacement ++ rest ++ "\n" ++ checks)
  try
    discard <| compile work bypass true
    throw <| IO.userError "accepted bypass of the saved proof"
  catch e =>
    unless e.toString.contains s!"bypassed {saved}" do throw e
    IO.println "Lean rejected the substitution of the handwritten proof."
  return caller ++ "\n" ++ checks

private def secants (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  checkLaw root bridge work receiver omega mathlib check
    {folder := "secants", stem := "mean", title := "Mean", parent := "poincare",
     reference := "Poincare.Secants.Reference", count := 2, termsFile := "mean.json"} [
    ("return_from_secant", "action(s, t, z)", "action(t, s, z)"),
    ("average_nonzero", "vanishes(t, mean, stopped)", "vanishes(s, mean, stopped)"),
    ("average_nonzero", "z)), displacement)", "z)), stopped)")]
    fun dir examples => do
      discard <| compile work (root / ".out/upstream/mathlib4/Mathlib/Dynamics/Flow.lean") true
      let (_, rest) ← split (← IO.FS.readFile (dir / "Secants.lean")) "private theorem nonzero"
      let (argument, _) ← split rest "theorem lift"
      let caller := "import ReceiveMean\nimport Flow\nimport Mathlib.Analysis.Complex.Basic\n" ++
        "namespace Poincare.Secants\nopen Set\nprivate theorem nonzero" ++ argument
      requireSaved work caller (← IO.FS.readFile (examples / "CheckMean.lean"))
        "Transported.average_nonzero" "Reference.average_nonzero"
  if check then IO.println "Both secant proofs agree and the complex flow caller checks."

private def prices (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  checkLaw root bridge work receiver omega mathlib check
    {folder := "prices", stem := "charge", title := "Charge"} [
    ("pool_costs", "raise(y, j, n, high_y, count_y)", "raise(y, j, n, high_y, count_x)"),
    ("pool_costs", "raise(x, i, n, high_x, count_x)", "raise(x, i, n, high_y, count_x)"),
    ("pool_costs", "distribute(x, y, n)", "distribute(y, x, n)")] fun dir _ => do
      let (_, body) ← split (← IO.FS.readFile (dir / "CostPooling.lean")) "open scoped NNReal"
      let (pool, _) ← split body "theorem degree_le"
      return "import Mathlib.Basic.NNReal.Basic\nimport ReceiveCharge\nopen scoped NNReal" ++ pool
  if check then IO.println "The saved terms agree and the frame cost bound checks."

private def colength (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  checkLaw root bridge work receiver omega mathlib check
    {folder := "colength", stem := "eliminate", title := "Elimination"} [
    ("shear_row", "add_map(row, scale(coeff, pivot))", "add_map(pivot, scale(coeff, row))"),
    ("shear_row", "scale_map(coeff, pivot)", "scale_map(coeff, row)"),
    ("shear_row", "stable(coeff, apply(pivot), base)", "stable(coeff, apply(pivot), good)")]
    fun dir examples => do
      let rows ← IO.FS.readFile (dir / "RowRemoval.lean")
      let checks ← IO.FS.readFile (examples / "CheckRemoval.lean")
      requireSaved work rows checks "Transported.shear_row" "Inequality.Ramification.Reference.shear_row"
  if check then IO.println "The saved terms agree and determinant divisibility survives row removal."

private def symmetric (root bridge work : FilePath) (receiver omega mathlib : String)
    (check : Bool) : IO Unit := do
  let dir := root / "landmarks/riemann/inequality/ramification/symmetric"
  let examples := bridge / "examples/symmetric"
  discard <| compile work (examples / "Intertwine.lean")
  let log ← compile work (examples / "ExportRestriction.lean")
  let source ← exportSource log
  omegaControls root work source [
    ("intertwine", "assocA(a, b, l)", "assocA(b, a, l)"),
    ("intertwine", "mixed(a, l, y)", "mixed(a, l, x)"),
    ("intertwine", "assocB(l, x, y)", "assocB(l, y, x)")]
  let (native, lifted) ← replayEquivalent root work dir receiver "restrict" source 1
  IO.FS.writeBinFile (work / "restrict.json") (← IO.FS.readBinFile (work / "from_lean/terms.json"))
  -- Keep the forwarding test separate from the measured law and its callers.
  let forward ← exportSource log "forward-source "
  emit root (work / "forward") "main.omg" forward
  let (_, control) ← replayModule (work / "forward") receiver forward
  IO.print (← compile work (dir / "ReceiveRestrict.lean"))
  IO.print (← compile work (examples / "CheckRestriction.lean"))
  let caller := work / "Trial.lean"
  IO.FS.writeFile caller (← consumerSource dir (examples / "PowerChecks.lean")
    "CheckRestriction" "ReceiveRestrict"
    ["TensorAction", "OrbitColumns", "WordOrbits", "SymmetricPower", "PurePowers"])
  IO.print (← compile work caller true)
  let report := Json.mkObj [
    ("omega", .str omega), ("lean", .str githash), ("mathlib", .str mathlib),
    ("reference_sha256", ← digest (work / "Intertwine.lean")),
    ("export_sha256", ← digest (work / "ExportRestriction.lean")),
    ("reader_sha256", ← digest (work / "ReceiveRestrict.lean")),
    ("comparison_sha256", ← digest (work / "CheckRestriction.lean")),
    ("caller_sha256", ← digest caller), ("native", native), ("from_lean", lifted),
    ("forwarding_control", control)]
  IO.FS.writeFile (work / "report.json") (report.pretty ++ "\n")
  if check then
    let baseline ← IO.ofExcept (Json.parse (← IO.FS.readFile (examples / "report.json")))
    unless report == baseline do throw <| IO.userError s!"changed symmetric power evidence in {work}"
    IO.println "The shared universe, restored law and symmetric powers match the recorded run."

def main (args : List String) : IO Unit := do
  let reuse := args.contains "--built"
  let args := args.erase "--built"
  unless args.all (["--product", "--euler", "--height", "--gap", "--helpers", "--symmetric", "--prices", "--colength", "--secants", "--interfaces", "--check"].contains ·) &&
      (args.erase "--check").length ≤ 1 && args.eraseDups == args do
    throw <| IO.userError "usage: lean --run tools/correspondence/Roundtrip.lean [--product|--euler|--height|--gap|--helpers|--symmetric|--prices|--colength|--secants|--interfaces] [--check] [--built]"
  let root ← IO.currentDir
  let bridge := root / "tools/correspondence"
  let omega ← pin ".omega" "omega-revision"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Lean"
  if args.contains "--interfaces" then
    discard <| interfaces root omega true
    return
  let mathlib ← pin ".out/upstream/mathlib4" "mathlib-revision"
  let receiver ← if reuse then do
    let path := root / "receiver/target/debug/examples/definitions"
    unless ← path.pathExists do throw <| IO.userError "build the definitions receiver first"
    IO.println s!"Using prebuilt receiver {path}"
    pure path.toString
  else buildReceiver root
  let work := root / "receiver/target" / s!"roundtrip-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"

  for name in ["Extract", "Lift", "Receive"] do
    discard <| compile work (bridge / s!"{name}.lean")
  if !(args.erase "--check").isEmpty then
    let outputs ← interfaces root omega false
    let headers := if args.contains "--helpers" then [("cancel", "cancel"), ("frame", "frame")]
      else if args.contains "--symmetric" then [("restrict", "headers")]
      else if args.contains "--prices" then [("charge", "headers")]
      else if args.contains "--secants" then [("mean", "headers")]
      else if args.contains "--colength" then [("eliminate", "headers")]
      else if args.contains "--gap" then [("gap", "headers")]
      else if args.contains "--height" then [("height", "headers")]
      else [("product", "headers"), ("insert", "insert")]
    for (input, target) in headers do
      IO.FS.writeBinFile (work / (target ++ ".txt")) (← IO.FS.readBinFile (outputs / (input ++ ".stdout")))
    let mut compare := (← IO.FS.readFile (bridge / "Compare.lean")) ++ "\n" ++
      (← IO.FS.readFile (bridge / "CompareAuthored.lean"))
    if args.contains "--euler" || args.contains "--gap" || args.contains "--helpers" then
      compare := compare ++ "\n" ++ (← IO.FS.readFile (bridge / "Inline.lean"))
    IO.FS.writeFile (work / "Compare.lean") compare
    discard <| compile work (work / "Compare.lean")
    if args.contains "--height" then
      return ← height root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--gap" then
      return ← gap root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--helpers" then
      return ← helpers root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--secants" then
      return ← secants root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--prices" then
      return ← prices root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--colength" then
      return ← colength root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--symmetric" then
      return ← symmetric root bridge work receiver omega mathlib (args.contains "--check")
    let proof ← product root bridge work receiver omega mathlib (args.contains "--check")
    if args.contains "--euler" then
      euler root bridge work receiver proof (args.contains "--check")
    return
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
