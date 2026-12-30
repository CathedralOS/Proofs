import Adaptive
import Lean.Util.CollectAxioms

namespace Inequality.Adaptive
open Lean New Adic

example (fields : Construction.Fields) (h : Projection.HeckeEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (2 + 1 / 10 ^ 50 : ℝ) * (D.f * D.a * D.logB ^ 4) :=
  Projection.adaptive fields h D hl

-- The fixed overhead alone would exceed the target.
example : coefficient < 2 * Weighted.overhead ∧ 2 * Weighted.overhead < 2.00001 := by
  norm_num [coefficient, Weighted.overhead]

-- Dropping even one unit from the variable-weight price would no longer
-- absorb the rounding bound 2H + 2.
example (H : ℝ) (h : 45 ≤ H) : (2 * H + 3) * rate H < 2 * H + 2 := by
  have pos : 0 < H := by linarith
  unfold rate
  field_simp
  linarith

run_cmd do
  let target ← getConstInfo ``Criterion.fromAdaptive
  let old ← getConstInfo ``Criterion.fromHecke
  unless old.type == target.type && target.levelParams.isEmpty do
    throwError "Changed the Hecke premise or one of the five conclusions"
  for name in [``Criterion.fromAdaptive, ``Projection.adaptive, ``Adaptive.tangent] do
    let used ← collectAxioms name
    unless used.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {used}"
  let env ← getEnv
  let mut pending := #[``Criterion.fromAdaptive]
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
  for name in [``Projection.adaptive, ``Adaptive.rounding, ``Adaptive.estimate, ``Adaptive.tight,
      ``Adaptive.eightUnits, ``Adaptive.operators, ``Hecke.Exchanges.five, ``Transported.recover_norm,
      ``Adaptive.family, ``Adaptive.step, ``Adaptive.preimage, ``Adaptive.tangent, ``Weighted.joint,
      ``Transported.reach, ``Transported.joint_cost] do
    unless seen.contains name do throwError "No proof path to {name}"
  for name in [``Criterion.fromHecke, ``Hecke.Operators.comparison, ``Comparison.Inputs.estimate,
      ``Projection.heightCost, ``Weighted.family, ``Weighted.overhead, ``Weighted.preimage] do
    if seen.contains name then throwError "Fell back to {name}"
  let saved := seen.toArray.filter (·.getPrefix == `Transported)
  unless saved.size == 48 do throwError "Wrong saved proof count {saved.size}"
  logInfo m!"Verified {saved.size} saved Omega dependencies and the adaptive Hecke bound"

end Inequality.Adaptive
