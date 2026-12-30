import Weighted
import Tuned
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
  `Bounds, `FromRatios, `Normalize, `Scalar, `Scale, `Restriction, `Projection, `FromChain,
  `Price, `Selection, `Tuned, `Preimage, `Energy, `Reach, `Deficit, `Family, `AllowanceWeighted, `Weighted]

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
  for name in [``Criterion.fromWeighted, ``Projection.weighted,
      ``Criterion.fromThreshold, ``Projection.tuned, ``Criterion.fromChain, ``Inequality.Short.Estimates.spanning,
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
  let tuned ← getConstInfo ``Criterion.fromThreshold
  unless tuned.type == result.type && tuned.levelParams == result.levelParams do
    throwError "Changed the short-vector assumptions"
  let (steps, _, _) ← follow ``Criterion.fromThreshold false
  for name in [``Projection.tuned, ``Inequality.Threshold.budget, ``Inequality.Threshold.completion,
      ``Inequality.Threshold.room, ``Inequality.Threshold.relax, ``Inequality.Short.five,
      ``Inequality.Covolume.compareFamily, ``Inequality.Spread.fullCount] do
    unless steps.contains name do throwError "Skipped {name}"
  for name in [``Criterion.fromChain, ``Projection.sharp10, ``Inequality.Covolume.comparison10] do
    if steps.contains name then throwError "Used the old threshold through {name}"
  let inventory ← measure ``Criterion.fromThreshold
  unless inventory.getObjValD "saved_omega" == toJson (expected.qsortOrd) do
    throwError "Unexpected saved proofs at the lower threshold"
  let weighted ← getConstInfo ``Criterion.fromWeighted
  unless weighted.type == result.type && weighted.levelParams == result.levelParams do
    throwError "Changed the arithmetic inputs or the five conclusions"
  let (path, _, _) ← follow ``Criterion.fromWeighted false
  for name in [``Projection.weighted, ``Inequality.Weighted.comparison,
      ``Inequality.Weighted.joint, ``Inequality.Weighted.tangent, ``Inequality.Weighted.preimage,
      ``Inequality.Weighted.step, ``Inequality.Weighted.family, ``Inequality.Weighted.budget,
      ``Inequality.Threshold.completion, ``Inequality.Short.Estimates.spanning,
      ``Transported.advance_gap, ``Transported.reach, ``Transported.contract] do
    unless path.contains name do throwError "Weighted path skips {name}"
  for name in [``Criterion.fromThreshold, ``Projection.tuned, ``Inequality.Spread.fullCount,
      ``New.isSpread_of_second_moment, ``Inequality.Threshold.relax, ``Inequality.Threshold.compare] do
    if path.contains name then throwError "Fell back to {name}"
  let finalCost ← measure ``Criterion.fromWeighted
  let required := expected ++ #["Transported.advance_gap", "Transported.reach"]
  unless finalCost.getObjValD "saved_omega" == toJson required.qsortOrd do
    throwError "Unexpected saved proofs on the weighted path"
  logInfo m!"Checked {required.size} Omega definitions on the weighted path"
  let routes := #[baseline, ← measure ``Criterion.fromSharpRemainder, ← measure ``Criterion.fromMatchedDimension,
    ratios, ← measure ``Criterion.fromChain, inventory, finalCost]
  let some dir := (System.FilePath.mk (← getFileName)).parent | throwError "Missing report directory"
  IO.FS.writeFile (dir / "chain.json") ((toJson routes).pretty ++ "\n")

end ShortChecks

open New in
example (fields : Construction.Fields) (h : Projection.ChainEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 5.00001 * (D.f * D.a * D.logB ^ 4) := by
  convert Projection.tuned fields h D hl using 1
  norm_num

-- Coefficient 5 cannot pay the same error budget for any H ≥ L/2.
open Real in
example {L H e : ℝ} (hl : 45 ≤ L) (half : L ≤ 2 * H) (he : 0 < e) :
    (1 - 4 / exp H ^ 2) * (5 * (L * e)) <
      5 * e + L * e + 2 * exp L + 4 * (2 * H - 1 / 2) * e := by
  have pl : 0 < L := by linarith
  apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  linarith only [mul_le_mul_of_nonneg_right half he.le, he, exp_pos L]

open New in
example (fields : Construction.Fields) (h : Projection.ChainEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 3.00001 * (D.f * D.a * D.logB ^ 4) := by
  convert Projection.weighted fields h D hl using 1
  norm_num

-- The unweighted Cauchy–Schwarz estimate permits x = 1/2 at α = 1/4,
-- even with no error. It cannot yield the new preimage bound alone.
example : (1 / 2 : ℝ) ^ 2 ≤ 1 / 4 ∧
    (1 + 999999 * (1 / 4 : ℝ)) / 1000000 < 1 / 2 := by norm_num
