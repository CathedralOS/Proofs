import FromChain
import Lean.Util.CollectAxioms

-- Paying the scalar just once loses the cancellation when it is below one.
open Real in
example : exp (-1) * (exp (-1) * exp 2) = 1 ∧ 1 < exp (-1) * exp 2 := by
  rw [← exp_add, ← exp_add]
  norm_num [exp_zero, one_lt_exp_iff]

namespace ShortChecks
open Lean

-- Match the local boundary and structural edges of tools/dependencies/Closure.lean.
-- Count a shared expression once within each type, value or recursor rule.
private def nodes (e : Expr) : IO Nat := do
  let count ← IO.mkRef 0
  e.forEach fun _ => count.modify (· + 1)
  count.get

private def localModules := #[`Background, `Positive, `Analytic, `Systems, `Model, `Averaging,
  `Stabilizers, `Field, `Tower, `Split, `Discriminant, `Realize, `Projectors, `Divisibility,
  `HeightBase, `Covolume, `Sharp, `Dimension, `Adic, `Models, `Realization, `Endpoint, `Products, `Charges,
  `Bounds, `FromRatios, `Normalize, `Scalar, `Scale, `Restriction, `Projection, `FromChain]

private def follow (root : Name) (full : Bool) : Elab.Command.CommandElabM (NameSet × Nat × Nat) := do
  let env ← getEnv
  let mut pending := #[root]
  let mut visited : NameSet := {}
  let mut types := 0
  let mut bodies := 0
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    let some i := env.getModuleIdxFor? name | continue
    unless localModules.contains env.header.moduleNames[i.toNat]! do continue
    visited := visited.insert name
    let info ← getConstInfo name
    let mut values := (info.value? (allowOpaque := true)).toList
    let mut structureRefs := []
    match info with
    | .axiomInfo _ => throwError "Local axiom {name}"
    | .inductInfo ind => structureRefs := ind.all ++ ind.ctors
    | .ctorInfo c => structureRefs := [c.induct]
    | .recInfo r =>
      structureRefs := r.all ++ r.rules.map (·.ctor)
      values := r.rules.map (·.rhs)
    | _ => pure ()
    if full then
      types := types + (← nodes info.type)
      pending := pending ++ structureRefs.toArray ++ info.type.getUsedConstantsAsSet.toArray
    for value in values do
      if full then bodies := bodies + (← nodes value)
      pending := pending ++ value.getUsedConstantsAsSet.toArray
  return (visited, types, bodies)

private def measure (root : Name) : Elab.Command.CommandElabM Json := do
  let (full, types, bodies) ← follow root true
  let (path, _, _) ← follow root false
  let saved := path.toArray.filter (·.getPrefix == `Transported)
  return Json.mkObj [
    ("root", toJson root.toString), ("reachable_local_declarations", toJson full.toArray.size),
    ("local_type_nodes", toJson types), ("local_body_nodes", toJson bodies),
    ("saved_omega", toJson ((saved.map Name.toString).qsortOrd))]

run_cmd do
  let previous ← getConstInfo ``Criterion.fromMatchedDimension
  let result ← getConstInfo ``Criterion.fromChain
  let expectedType := previous.type.replace fun e =>
    if e.isConstOf ``Projection.MatchedEstimates then some (mkConst ``Projection.ChainEstimates)
    else none
  unless result.levelParams.isEmpty && previous.type != expectedType && result.type == expectedType do
    throwError "Changed field, premise or conclusions"
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in [``Criterion.fromChain, ``Inequality.Short.Estimates.spanning,
      ``Inequality.Short.support, ``Inequality.Short.Source.span] do
    let used ← collectAxioms name
    unless used.all permitted.contains do throwError "Unexpected axioms for {name} in {used}"
  let (visited, _, _) ← follow ``Criterion.fromChain false
  let saved := (visited.toArray.filter (·.getPrefix == `Transported)).map Name.toString
  let report ← IO.ofExcept <| Json.parse (include_str "covolume.json")
  let names ← IO.ofExcept <| (report.getObjVal? "omega_translations").bind
    (fromJson? (α := Array String))
  let expected := (names.erase "Transported.index_budget") ++
    #["Transported.joint_cost", "Transported.multiply_bound", "Transported.normalize_square"]
  unless saved.qsort (· < ·) == expected.qsort (· < ·) do
    throwError "Unexpected Omega dependencies {saved}"
  for name in [``Projection.sharp10, ``Inequality.Adic.Ratios.Lifts.volume,
      ``Inequality.Adic.Ratios.turnCharge, ``Inequality.Short.Stable.apply,
      ``Inequality.Short.Estimates.spanning, ``Inequality.Short.support, ``Inequality.Short.allowance,
      ``Inequality.Divisibility.Rates.scalar_le, ``Inequality.System.size_smul] do
    unless visited.contains name do throwError "Skipped {name}"
  logInfo m!"Checked {saved.size} Omega definitions on the path through short vectors"
  let baseline ← measure ``Criterion.fromCovolume
  unless baseline.getObjValD "reachable_local_declarations" == report.getObjValD "reachable_local_declarations" &&
      baseline.getObjValD "saved_omega" == report.getObjValD "omega_translations" do
    throwError "Covolume dependency walk disagrees with the independent inventory {baseline}"
  let ratios ← measure ``Criterion.fromRatios
  unless ratios.getObjValD "saved_omega" == baseline.getObjValD "saved_omega" do
    throwError "Missing path through the adic endpoint"
  let routes := #[baseline, ← measure ``Criterion.fromSharpRemainder, ← measure ``Criterion.fromMatchedDimension,
    ratios, ← measure ``Criterion.fromChain]
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "Missing report directory"
  IO.FS.writeFile (dir / "chain.json") ((toJson routes).pretty ++ "\n")

end ShortChecks
