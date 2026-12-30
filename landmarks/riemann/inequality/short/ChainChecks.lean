import LocalCost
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
