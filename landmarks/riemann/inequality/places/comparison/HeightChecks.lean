import HeightCost
import Lean.Util.CollectAxioms

namespace Inequality.Adic.Comparison
open Lean New

-- This route uses the same operator inputs as fromComparison.
-- The weaker ChainEstimates only supplies a single-lift cost of L units.
run_cmd do
  let target ← getConstInfo ``Criterion.fromHeightCost
  let old ← getConstInfo ``Criterion.fromComparison
  let chain ← getConstInfo ``Criterion.fromWeighted
  unless old.type == target.type && target.levelParams.isEmpty && target.type != chain.type do
    throwError "Changed the comparison premise or one of the five conclusions"
  for name in [``Criterion.fromHeightCost, ``Projection.heightCost, ``Ratios.nineUnits] do
    let used ← collectAxioms name
    unless used.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {used}"
  let env ← getEnv
  let mut pending := #[``Criterion.fromHeightCost]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[i.toNat]!
    if moduleName.getRoot == `Mathlib || moduleName.getRoot == `Init ||
        moduleName.getRoot == `Lean || moduleName.getRoot == `Std then continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in [``Projection.heightCost, ``Inputs.estimate, ``SystemData.tight, ``Ratios.nineUnits,
      ``Operators.compression, ``Lift.finite, ``Lift.infinite, ``Coordinates.primitive,
      ``Weighted.family, ``Weighted.joint, ``Transported.reach, ``Transported.cancel] do
    unless seen.contains name do throwError "No proof path to {name}"
  for name in [``Criterion.fromComparison, ``Criterion.fromWeighted, ``Projection.tuned,
      ``Projection.weighted, ``Ratios.costs, ``SystemData.bounds] do
    if seen.contains name then throwError "Fell back to {name}"
  let saved := (seen.toArray.filter (·.getPrefix == `Transported)).map Name.toString
  let report ← IO.ofExcept <| Json.parse (include_str "chain.json")
  let routes ← IO.ofExcept report.getArr?
  let some weighted := routes.find? (fun obj => obj.getObjValD "root" == Json.str "Criterion.fromWeighted")
    | throwError "Missing reference inventory"
  unless toJson saved.qsortOrd == weighted.getObjValD "saved_omega" do
    throwError "Wrong saved proof dependencies {saved}"
  logInfo m!"Checked {saved.size} saved Omega definitions, both determinant norms and the nine-unit bound"

example (fields : Construction.Fields) (h : Projection.ComparisonEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 2.00001 * (D.f * D.a * D.logB ^ 4) := by
  convert Projection.heightCost fields h D hl using 1
  norm_num

-- A budget of eight units loses the positive lower-order charge.
example (L : ℝ) : 8 * L < 13 + 8 * L := by linarith

end Inequality.Adic.Comparison
