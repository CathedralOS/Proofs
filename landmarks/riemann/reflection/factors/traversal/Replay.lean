import Lean.Data.Json

/-! Replay the recursive Omega product against Lean and the Euler caller. -/
open Lean System

private def run (job : IO.Process.SpawnArgs) (refusal : Option String := none) : IO String := do
  let out ← IO.Process.output job
  let log := out.stdout ++ out.stderr
  match refusal with
  | none =>
    unless out.exitCode == 0 do throw <| IO.userError s!"{job.cmd} failed\n{log}"
  | some why =>
    unless out.exitCode == 1 && log.contains why do
      throw <| IO.userError s!"expected refusal {why}, got {out.exitCode}\n{log}"
    IO.println s!"Refused as expected ({why})."
  return out.stdout

private def checkPin (dir pin : FilePath) : IO Unit := do
  let head ← run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}
  unless head.trimAscii == (← IO.FS.readFile pin).trimAscii do
    throw <| IO.userError s!"expected {dir} at {pin}"

private def replaceOnce (input before after : String) : IO String := do
  let [left, right] := input.splitOn before
    | throw <| IO.userError s!"expected a single occurrence of {before}"
  return left ++ after ++ right

private def compile (work file : FilePath) (mathlib := false) : IO Unit := do
  let some name := file.fileName | throw <| IO.userError "missing module name"
  let localFile := work / name
  if file != localFile then IO.FS.writeBinFile localFile (← IO.FS.readBinFile file)
  let lean ← IO.appPath
  let args := #["-j1", "-DwarningAsError=true", "-R", work.toString, "-o",
    (localFile.withExtension "olean").toString, localFile.toString]
  let env := #[("LEAN_PATH", some work.toString)]
  if mathlib then
    IO.print (← run {
      cmd := (lean.withFileName "lake").toString,
      cwd := some ".out/upstream/mathlib4", args := #["env", lean.toString] ++ args, env})
  else
    discard <| run {cmd := lean.toString, args, cwd := some work, env}

/-- The independently specified single-factor certificate must be exactly
the first three definitions used in the finite-product caller. -/
private def checkFactor (receiver dir : FilePath) : IO Unit := do
  let cert := "impossible.certificate"
  let certify := fun args => run {cmd := receiver.toString, cwd := some dir, args := #["impossible"] ++ args}
  discard <| certify #["extract", "proof.psi", cert]
  IO.print (← certify #["verify", cert])
  IO.print (← certify #["controls", cert])
  let terms ← certify #["terms", cert]
  let rows ← IO.ofExcept (Json.parse terms >>= Json.getArr?)
  let allRows ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "terms.json")) >>= Json.getArr?)
  unless rows.size == 3 && allRows.size == 6 && allRows.take 3 == rows do
    throw <| IO.userError "the impossible certificate differs from the product prefix"
  IO.FS.writeFile (dir / "certificate.json") terms

def main (args : List String) : IO Unit := do
  unless args.isEmpty do throw <| IO.userError "usage: lean --run Replay.lean"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "expected pinned Lean"
  checkPin ".omega" "omega-revision"
  checkPin ".out/upstream/mathlib4" "mathlib-revision"
  let root ← IO.currentDir
  let omega := root / ".omega"
  let receivers := root / "receiver/target/debug/examples"
  for name in ["traversal", "definitions"] do
    unless ← (receivers / name).pathExists do throw <| IO.userError s!"build the {name} receiver first"
  let bridge := root / "tools/correspondence"
  let factors := root / "landmarks/riemann/reflection/factors"
  let here := factors / "traversal"
  let work := root / ".out" / s!"traversal-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"

  -- Run the Lean exporter before reading the native module or its envelope.
  IO.FS.writeFile (work / "Compare.lean") ((← IO.FS.readFile (bridge / "Compare.lean")) ++
    (← IO.FS.readFile (bridge / "Inline.lean")))
  IO.FS.writeFile (work / "Export.lean") ("import Compare\nimport Reference\n" ++
    (← IO.FS.readFile (bridge / "Lift.lean")) ++ (← IO.FS.readFile (here / "Export.lean")))
  for file in [bridge / "Extract.lean", work / "Compare.lean", here / "Reference.lean",
      work / "Export.lean"] do
    compile work file

  let envelope ← IO.FS.readFile "receiver/envelope.omg"
  let replay := fun (receiver : FilePath) (mode : Array String)
      (name input : String) (compileError receiverError : Option String) => do
    let dir := work / name
    IO.FS.createDir dir
    IO.FS.writeFile (dir / "main.omg") (input ++ envelope)
    discard <| run {
      cmd := (omega / "target/debug/omega").toString, cwd := some dir,
      env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)],
      args := #["--emit-psi", "proof.psi", "main.omg"]} compileError
    let psi := dir / "proof.psi"
    if compileError.isSome then
      if ← psi.pathExists then throw <| IO.userError "refused compilation left a proof"
    else
      let rows ← run {cmd := receiver.toString, cwd := some dir, args := mode.push "proof.psi"} receiverError
      if receiverError.isNone then
        IO.FS.writeFile (dir / "terms.json") rows
        IO.println s!"{name} checked {(← psi.metadata).byteSize} bytes"

  let test := replay (receivers / "traversal") #[]
  test "from-lean" (← IO.FS.readFile (work / "authored.omg")) none none
  test "from-lean-skip" (← IO.FS.readFile (work / "shallow.omg")) none none
  let source ← IO.FS.readFile (here / "product.omg")
  test "native" source none none
  test "wrong-proof" (← replaceOnce source "each(j), valid(prior)" "each(j), each(j)")
    (some "ArgumentTypeMismatch") none
  let recurse := "checked_product::<u, w, v, X, W, I>(one, mul, P, pack, value, valid, f, closed, unit, each, tail)"
  test "cycle" (← replaceOnce source recurse (recurse.replace "tail)" "xs)"))
    (some "recursive mathematical call must use a recursive field") none
  let cons := "case Cons(head: I, tail: Items<I>);"
  let mismatch := some "different list declaration block"
  test "cases" (← replaceOnce source ("case Nil;\n    " ++ cons) (cons ++ "\n    case Nil;")) none mismatch
  test "fields" (← replaceOnce source cons "case Cons(tail: Items<I>, head: I);") none mismatch
  -- A discharged machine contract is still an assumption in this carrier.
  let extra := "\ndata Extra { case Start; case Next(prior: Extra); }\n" ++
    "machine reflexive(x: Extra) ensures |proof|::Identity::<Extra>(x, x) {}\n"
  test "assumption" (source ++ extra) none (some "unexpected axioms")
  test "skip-head" (← replaceOnce source
    "pack(mul(f(j), value(prior)), closed(f(j), value(prior), each(j), valid(prior)))" "prior") none none
  test "skip-tail" (← replaceOnce source recurse "pack(one, unit)") none none

  for (native, lifted) in [("native", "from-lean"), ("skip-tail", "from-lean-skip")] do
    unless (← IO.FS.readFile (work / native / "terms.json")) ==
        (← IO.FS.readFile (work / lifted / "terms.json")) do
      throw <| IO.userError s!"different restored terms in {native} and {lifted}"
    IO.println s!"Matched {native} and {lifted} kernel exports byte for byte."

  let product ← IO.FS.readFile (factors / "product.omg")
  let ordinary := replay (receivers / "definitions") #["module"]
  ordinary "product" product none none
  checkFactor (receivers / "definitions") (work / "product")
  -- Same type, but the body of at_index no longer calls the saved helper.
  ordinary "inline" (← replaceOnce product
    "introduce(factor::<X, I>(one, sub, mul, inv, coeff, power, i),"
    "introduce(sub(one, mul(coeff(i), inv(power(i)))),") none none

  let checksum := if Platform.isOSX then "shasum" else "sha256sum"
  let flags := if Platform.isOSX then #["-a", "256"] else #[]
  IO.print (← run {
    cmd := checksum, cwd := some work,
    args := flags ++ #["-c", (here / "artifacts.sha256").toString]})

  compile work (bridge / "Receive.lean")
  let caller ← replaceOnce (← IO.FS.readFile (factors / "Factors.lean"))
    "(fun f P closed unit each => Finset.prod_induction f P closed unit each)"
    "(productInduction S)"
  let challenge ← replaceOnce (← IO.FS.readFile (here / "Challenge.lean")) "-- @caller" caller
  IO.FS.writeFile (work / "Challenge.lean") challenge
  compile work (work / "Challenge.lean") true
