import Lean

/-! Replay the saved orbit arguments in the Lean arithmetic reduction. -/
open Lean System

private def run (args : IO.Process.SpawnArgs) : IO String := do
  let result ← IO.Process.output args
  unless result.exitCode == 0 do
    throw <| IO.userError s!"{args.cmd} failed\n{result.stdout}{result.stderr}"
  return result.stdout

private def pin (dir : FilePath) (revision : String) : IO Unit := do
  let head ← run {cmd := "git", cwd := some dir, args := #["rev-parse", "HEAD"]}
  unless head.trimAscii == (← IO.FS.readFile revision).trimAscii do
    throw <| IO.userError s!"Expected {revision} for {dir}"

private structure Proof where
  source : String
  original : String
  mutation : String
  declaration : String

private def exportProof (root src work : FilePath) (proof : Proof)
    (additional : List (String × String × String)) : IO Unit := do
  let omega := root / ".omega"
  let compiler : IO.Process.SpawnArgs := {
    cmd := (omega / "target/debug/omega").toString, cwd := some work,
    env := #[("OMEGA_LIBRARY_ROOT", some (omega / "source/library").toString)] }
  let source := (← IO.FS.readFile (src / proof.source)) ++ (← IO.FS.readFile "receiver/envelope.omg")
  IO.FS.writeFile (work / "main.omg") source
  discard <| run {compiler with args := #["--emit-psi", "proof.psi", "main.omg"]}
  let receiver := root / "receiver/target/debug/examples/definitions"
  let terms ← run {cmd := receiver.toString, cwd := some work, args := #["module", "proof.psi"]}
  IO.FS.writeFile (work / "proof.json") terms
  IO.print (← run {
    cmd := "sha256sum", cwd := some work,
    args := #["-c", (src / "artifacts.sha256").toString]})
  let cases := (proof.original, proof.mutation, proof.declaration) :: additional
  for (original, mutation, declaration) in cases, index in [:cases.length] do
    let bad := source.replace original mutation
    let suffix := if index == 0 then "" else toString index
    let file := s!"Wrong{suffix}.omg"
    IO.FS.writeFile (work / file) bad
    let test ← IO.Process.output {compiler with args := #["--check", file]}
    let log := test.stdout ++ test.stderr
    IO.FS.writeFile (work / s!"wrong{suffix}.log") log
    unless bad != source && test.exitCode == 1 && log.contains declaration &&
        log.contains "ArgumentTypeMismatch" do
      throw <| IO.userError s!"Expected a type mismatch in {declaration}"

private structure Detour where
  receiver : String
  step : String
  target : String

private structure Plan where
  name : String
  source : FilePath
  proof : Proof
  files : List (FilePath × List String)
  baseline : Option String := none
  additional : List (String × String × String) := []
  report : Option String := none
  terms : String := "proof.json"
  detour : Option Detour := none

private def plan (root : FilePath) (args : List String) : IO Plan := do
  let project := root / "landmarks/riemann"
  let src := project / "inequality/ramification"
  let scalars := project / "construction/scalars"
  let base := ["ReceiveOrbit", "Orbit", "Differences", "Level", "Cut", "RealizeCut",
    "FromOrbits", "OrbitChecks"]
  match args with
  | ["--adjoints"] =>
    let adjoints := project / "inequality/places/comparison/adjoints"
    return {
      name := "adjoints", source := adjoints
      proof := ⟨"normal.omg", "commutes(y,killed)", "commutes(x,killed)", "normal_range"⟩
      additional := [("back(x,y,vanish", "back(y,x,vanish", "normal_range")]
      files := [(adjoints, ["ReceiveNormal", "GeneratedAdjoints", "WeightedActions", "AdjointChecks"])]
      detour := some ⟨"ReceiveNormal", "commutes y killed",
        "Inequality.Adic.Comparison.Reference.normal_range"⟩ }
  | ["--glued"] =>
    let rows := project / "inequality/places/comparison/rows"
    return {
      name := "glued", source := rows
      proof := ⟨"orthogonal.omg", "origin(e(k),z,killed)", "origin(e(k),z,eigen)", "orthogonal_sum"⟩
      additional := [("right(k,e(z),z,fixed", "right(k,e(z),z,killed", "orthogonal_sum")]
      files := [(rows, ["ReceiveOrthogonal", "GluedRows", "FalseLiftSplit",
        "GluedGrowth", "GluedOperators", "FrameBudget", "FrameTower", "GluedChecks"])]
      detour := some ⟨"ReceiveOrthogonal", "origin _ _ killed",
        "Inequality.Adic.Comparison.Reference.orthogonal_sum"⟩ }
  | ["--traces"] =>
    let traces := project / "inequality/places/metrics/traces"
    return {
      name := "traces", source := traces, terms := "triangular.json"
      proof := ⟨"triangular.omg", "previous(succ(k),shift(n,k,inside))",
        "previous(k,shift(n,k,inside))", "trace_shifted"⟩
      additional := [("extract(n,prior,one,column_one(n,ok))",
        "extract(n,prior,n,column_one(n,ok))", "trace_advance")]
      files := [(traces, ["ReceiveTriangular", "TraceRecurrence", "FiniteTraces",
        "TraceRallis", "TraceSharpness"])]
      detour := some ⟨"ReceiveTriangular", "previous (succ k) (shift n k inside)",
        "Inequality.Ramification.Reference.trace_shifted"⟩ }
  | ["--profile"] =>
    return {
      name := "profile", source := src / "profile"
      proof := ⟨"balanced.omg", "first,second,safe,upper", "second,first,safe,upper", "balanced"⟩
      files := [(src / "profile", ["ReceiveBalanced", "CriticalRatio", "GreedyChain",
        "AllCaps", "Degrees", "DeterminantProfile"])]
      detour := some ⟨"ReceiveBalanced", "scale _ _ costs",
        "Inequality.Ramification.Reference.balanced"⟩ }
  | ["--sweep"] =>
    return {
      name := "sweep", source := src / "sweep", terms := "sweep.json"
      proof := ⟨"preserve.omg", "scale(mul(correction,fee),incoming,old_pivot)",
        "scale(mul(correction,fee),incoming,old)", "preserve_entry"⟩
      files := [(src / "sweep", ["ReceiveSweep", "RowCorrection", "FreezeRows",
        "SweepBounds", "SweepWitness", "SweepChecks"])]
      detour := some ⟨"ReceiveSweep", "scale _ _ old_pivot",
        "Inequality.Ramification.Reference.preserve_entry"⟩ }
  | ["--exchange"] =>
    return {
      name := "exchange", source := src / "exchange", terms := "exchange.json"
      proof := ⟨"exchange.omg", "scale(mul(pivot,entry),replaced,cramer)",
        "scale(mul(pivot,entry),replaced,check)", "exchange_entry"⟩
      files := [(src / "exchange", ["ReceiveExchange", "ScaledDet", "PivotChoice",
        "ExchangeBound", "ExchangeChecks", "PairWitness"])]
      detour := some ⟨"ReceiveExchange", "scale _ _ cramer",
        "Inequality.Ramification.Reference.exchange_entry"⟩ }
  | ["--selection"] =>
    return {
      name := "selection", source := src / "selection", terms := "selected.json"
      proof := ⟨"selected.omg", "second(opposite(v),x,h)", "second(v,x,h)", "opposite_test"⟩
      files := [(src / "selection", ["ReceiveSelection", "SelectedPlaces", "LargestFamily",
        "PairTests", "PairTestsChecks"])]
      detour := some ⟨"ReceiveSelection", "second (opposite v) x h",
        "Inequality.Ramification.Reference.opposite_test"⟩ }
  | ["--probes"] =>
    return {
      name := "probes", source := src / "probes", terms := "span.json"
      proof := ⟨"span.omg", "small(j),tests(j)", "small(j),small(j)", "row_term"⟩
      files := [(src / "probes", ["ReceiveSpan", "MaximalTests", "RowSelection",
        "InfiniteBound", "JointProbes", "CommonChecks"])]
      baseline := "minors.json"
      detour := some ⟨"ReceiveSpan", "product j", "Inequality.Ramification.Reference.row_term"⟩ }
  | ["--minors"] =>
    return {
      name := "minors", source := src / "minors", terms := "maximal.json"
      proof := ⟨"maximal.omg", "mul(det,cost),budget,inverse", "mul(det,cost),budget,budget",
        "maximal_inverse"⟩
      files := [(src / "minors", ["ReceiveBudget", "ProbeColumns", "ProbeRadius",
        "MaximalMinor", "MinorCost", "WeightedBound", "MinorChecks", "BoundCertificate",
        "MinorCriterion", "FromMinors", "MinorInventory"])]
      baseline := "presentation.json"
      report := some "minors.json"
      detour := some ⟨"ReceiveBudget", "cramer i", "Inequality.Ramification.Reference.entry_bound"⟩ }
  | ["--colength"] =>
    return {
      name := "colength", source := src / "colength", terms := "eliminate.json"
      proof := ⟨"eliminate.omg", "scale_map(coeff,pivot)", "scale_map(coeff,row)", "shear_row"⟩
      files := [(src / "colength", ["ReceiveElimination", "RowRemoval", "FamilyExtension",
        "ColengthChecks", "BasisColength", "LatticeProbes", "PullbackFree", "GaugePresentation",
        "FromPresentation", "PresentationChecks"])]
      baseline := "arithmetic-frames.json"
      report := some "presentation.json"
      detour := some ⟨"ReceiveElimination", "scale_map coeff pivot",
        "Inequality.Ramification.Reference.shear_row"⟩ }
  | ["--prices"] =>
    return {
      name := "prices", source := src / "prices", terms := "charge.json"
      proof := ⟨"charge.omg", "raise(y,j,n,high_y,count_y)",
        "raise(y,j,n,high_y,count_x)", "pool_costs"⟩
      files := [(src / "prices", ["ReceiveCharge", "FrameRadius", "CostPooling",
        "FrameBudget", "PriceChecks"])]
      baseline := "columns.json"
      detour := some ⟨"ReceiveCharge", "raise x i n high_x count_x",
        "Inequality.Ramification.Reference.pool_costs"⟩ }
  | [] | ["--points"] =>
    let extra := if args.isEmpty then [] else
      [(src / "points", ["FreePoints", "Scalars", "FromPoints", "PointChecks", "Residues",
        "FromResidues", "ResidueChecks"]), (project / "inequality/short", ["LocalCost"]),
        (src / "points", ["Routes"])]
    return {
      name := "orbit", source := src, baseline := "chain.json"
      proof := ⟨"orbit.omg", "reverse(y(next(i)), y(i), sy(i))", "reverse(y(next(i)), y(i), sx(i))", "next_slot"⟩
      files := (src, base) :: extra
      report := if args.isEmpty then none else some "routes.json" }
  | ["--classes"] =>
    return {
      name := "classes", source := src / "classes"
      proof := ⟨"unique.omg", "in_level(s,t,hs,ht)", "in_level(s,t,ht,hs)", "unique_left"⟩
      files := [(src / "classes", ["ReceiveUnique", "ClassReps", "ClassForms", "ClassAction",
        "TranslateForms", "ClassCut", "FromClasses", "FromLevelClasses", "Witnesses", "ClassChecks"])]
      baseline := "routes.json", report := some "classes.json"
      detour := some ⟨"ReceiveUnique", "chain _ _ _ (solve _ _ _ h) (assoc _ _ _)",
        "Inequality.Ramification.Reference.move_right"⟩ }
  | ["--stabilizer"] =>
    return {
      name := "stabilizer", source := src / "stabilizer", terms := "gap.json"
      proof := ⟨"gap.omg", "grow(i,quotient(i),big)", "grow(i,scale(i),big)", "conjugate_gap"⟩
      files := [(src / "stabilizer", ["ReceiveGap", "UnitaryTrace", "Sharpness", "TraceTest",
        "PrincipalSize", "TrivialStabilizer", "ScalarLevel", "FromPrincipal", "PrincipalChecks"])]
      baseline := "classes.json", report := some "principal.json"
      detour := some ⟨"ReceiveGap", "grow i (quotient i) big",
        "Inequality.Ramification.Reference.conjugate_gap"⟩ }
  | ["--adelic"] =>
    return {
      name := "adelic", source := scalars, terms := "valuation.json"
      proof := ⟨"valuation.omg", "morph(z,b)", "morph(a,b)", "unit_value"⟩
      files := [(scalars, ["Supported", "UnitValue", "InsertKernel", "InsertLevel", "Separate",
        "ChosenLevel", "ScalarChecks"]), (src / "adelic", ["MatrixLevel", "FiniteGroup",
        "AdelicScaling", "FromAdeles", "AdelicChecks"])]
      baseline := "principal.json", report := some "adelic.json"
      detour := some ⟨"UnitValue", "morph _ _", "Quadratic.Level.Reference.unit_value"⟩ }
  | ["--contrast"] =>
    return {
      name := "contrast", source := src / "contrast", terms := "pivot.json"
      proof := ⟨"pivot.omg", "reverse(add(y,sum(g)),zero,hy)",
        "reverse(add(x,sum(g)),zero,hy)", "pivot"⟩
      files := [(src / "contrast", ["ReceivePivot", "Signs", "Marginals", "Columns",
        "FullCoordinates", "RestrictedBasis", "ContrastDimension", "EvaluationNorm",
        "StableLattice", "SignedBasis", "FormBasis", "ContrastChecks"])]
      baseline := "source.json"
      detour := some ⟨"ReceivePivot", "congr f g agree", "Inequality.Ramification.Reference.pivot"⟩ }
  | ["--symmetric"] | ["--source"] =>
    let full := args == ["--source"]
    let extra := if full then ["SourceAction", "FromSource", "SourceChecks"] else []
    return {
      name := (if full then "source" else "symmetric"), source := src / "symmetric", terms := "restrict.json"
      proof := ⟨"restrict.omg", "mixed(a,l,y)", "mixed(b,l,y)", "intertwine"⟩
      files := [(src / "symmetric", ["ReceiveRestrict", "TensorAction", "OrbitColumns",
        "WordOrbits", "SymmetricPower", "PurePowers", "ReindexAction"] ++ extra)]
      baseline := "forms.json", report := if full then some "source.json" else none
      detour := some ⟨"ReceiveRestrict", "mixed a l y", "Inequality.Ramification.Reference.intertwine"⟩ }
  | ["--forms"] =>
    return {
      name := "forms", source := src / "images", terms := "cancel.json"
      proof := ⟨"cancel.omg", "push(u,y)", "push(y,u)", "observe"⟩
      files := [(src / "images", ["ReceiveCancel", "ImageBound", "ClearedImage",
        "Collision", "ImageChecks"]),
        (src / "grid", ["IntegralGrid", "LowerCount", "FiniteClassSet", "FromForms", "FormChecks"])]
      baseline := "frames.json", report := some "forms.json"
      detour := some ⟨"ReceiveCancel", "push u y", "Inequality.Ramification.Reference.observe"⟩ }
  | ["--frames"] =>
    return {
      name := "frames", source := src / "frames", terms := "frame.json"
      proof := ⟨"frame.omg", "flip(a,c)", "flip(c,a)", "gram_right"⟩
      files := [(src / "frames", ["ReceiveFrame", "Gram", "IntegralGram", "ShortFrames",
        "LowerBound", "FromFrames", "FrameChecks"]),
        (src / "minimum", ["LatticeMinimum", "Spanning", "SeparateVectors", "MinimumChecks"]),
        (src / "spanning", ["SpanRank", "RankCount", "Growth", "GrowthChecks"])]
      baseline := "bounded.json", report := some "frames.json"
      detour := some ⟨"ReceiveFrame", "flip a c", "Inequality.Ramification.Reference.gram_right"⟩ }
  | ["--bounded"] =>
    return {
      name := "denominators", source := src / "denominators", terms := "clear.json"
      proof := ⟨"clear.omg", "cancel(y,m(s,m(r,q))", "cancel(y,m(s,m(x,q))", "clear_product"⟩
      files := [(src / "denominators", ["ReceiveClear", "ClearEntries", "FiniteClasses",
        "UniformDenominator", "ClassCount", "FromBounded", "BoundedChecks"])]
      baseline := "unitary.json", report := some "bounded.json"
      detour := some ⟨"ReceiveClear", "collect _ _ _", "Inequality.Ramification.Reference.clear_product"⟩ }
  | ["--unitary"] =>
    return {
      name := "unitary", source := src / "unitary", terms := "isometry.json"
      proof := ⟨"isometry.omg", "product(x,adj(x))", "product(x,x)", "norm_image"⟩
      files := [(src / "unitary", ["ReceiveIsometry", "NormImage", "RationalPoints",
        "UnitaryScalar", "StrictLevels", "SeparateGroups", "Standard"]),
        (src / "hilbert", ["ClassNorm", "ClassTransport"]),
        (src / "unitary", ["FromUnitary", "UnitaryChecks"])]
      baseline := "adelic.json", report := some "unitary.json"
      detour := some ⟨"ReceiveIsometry", "product x (adj x)", "Inequality.Ramification.Reference.norm_image"⟩ }
  | _ => throw <| IO.userError "usage: lean --run Replay.lean [--points|--classes|--stabilizer|--adelic|--unitary|--bounded|--frames|--forms|--symmetric|--source|--contrast|--prices|--colength|--minors|--probes|--selection|--exchange|--traces|--adjoints|--glued|--sweep|--profile]"

def main (args : List String) : IO Unit := do
  let root ← IO.currentDir
  let p ← plan root args
  let mathlib := root / ".out/upstream/mathlib4"
  pin (root / ".omega") "omega-revision"
  pin mathlib "mathlib-revision"
  unless githash == (← IO.FS.readFile "lean-revision").trimAscii.toString do
    throw <| IO.userError "Expected the pinned Lean compiler"
  let work := root / ".out" / s!"{p.name}-{← IO.monoNanosNow}"
  IO.FS.createDir work
  IO.println s!"Evidence in {work}"
  exportProof root p.source work p.proof p.additional
  let controls := p.source / "controls.sha256"
  if ← controls.pathExists then
    IO.print (← run {cmd := "sha256sum", cwd := some work, args := #["-c", controls.toString]})
  if p.terms != "proof.json" then
    IO.FS.writeBinFile (work / p.terms) (← IO.FS.readBinFile (work / "proof.json"))
  let reports := root / "landmarks/riemann/criterion/reports"
  if let some file := p.baseline then
    IO.FS.writeBinFile (work / file) (← IO.FS.readBinFile (reports / file))
  let paths ← run {cmd := "lake", cwd := some mathlib, args := #["env", "printenv", "LEAN_PATH"]}
  let lean ← IO.appPath
  let env := #[("LEAN_PATH", some s!"{work}:{paths.trimAscii}")]
  for (dir, files) in p.files do
    for name in files do
      let file := work / s!"{name}.lean"
      IO.FS.writeBinFile file (← IO.FS.readBinFile (dir / s!"{name}.lean"))
      let log ← run {
        cmd := lean.toString, env
        args := #["-j1", "-DwarningAsError=true", "-R", work.toString,
          "-o", (file.withExtension "olean").toString, file.toString]}
      IO.print log
      IO.FS.writeFile (work / s!"{name}.log") log
      let some test := p.detour | continue
      unless name == test.receiver do continue
      let detour := (← IO.FS.readFile file).replace test.step s!"id ({test.step})"
      let wrong := work / "Detour.lean"
      IO.FS.writeFile wrong detour
      let out ← IO.Process.output {
        cmd := lean.toString, env, args := #["-j1", "-DwarningAsError=true", wrong.toString] }
      let refusal := out.stdout ++ out.stderr
      IO.FS.writeFile (work / "detour.log") refusal
      unless out.exitCode == 1 && refusal.contains
          s!"different compiled proof body for {test.target}" do
        throw <| IO.userError "Expected rejection of an extra application of id"
  if p.detour.isSome && !(← (work / "detour.log").pathExists) then
    throw <| IO.userError "Missing proof-body control"
  if let some report := p.report then
    unless (← IO.FS.readBinFile (work / report)) == (← IO.FS.readBinFile (reports / report)) do
      throw <| IO.userError s!"Changed dependency inventory in {report}"
    IO.println s!"Reproduced {report}"
