import FloorCost
import Lean.Util.CollectAxioms

namespace Inequality.Adaptive
open Lean New Real
-- Keeping the old weight H and capping the price at 2H fails this
-- numerical estimate. Here the largest affordable count is 89.
example : let a : ℝ := 90 / 91
    let l := ⌊2 * (45 : ℝ) * rate 45 / a⌋₊
    ¬ exp (-(l * a)) ≤ 3 / exp 45 ^ 2 := by
  dsimp only
  have count : ⌊2 * (45 : ℝ) * rate 45 / (90 / 91)⌋₊ = 89 := by
    rw [Nat.floor_eq_iff (by norm_num [rate])]
    norm_num [rate]
  rw [count, not_le, div_lt_iff₀ (by positivity), sq, ← exp_add, ← exp_add]
  have bound : 3 < exp (3 / 4) * exp (3 / 4) := by nlinarith [add_one_le_exp (3 / 4)]
  rw [← exp_add] at bound
  exact bound.trans_le (exp_le_exp.mpr (by norm_num))


run_cmd do
  let before ← getConstInfo ``estimate
  let after ← getConstInfo ``previous_price
  unless before.type == after.type do throwError "Changed the Hecke inputs or comparison target"
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut pending := #[``previous_price]
  while let some current := pending.back? do
    pending := pending.pop
    if seen.contains current then continue
    seen := seen.insert current
    let some i := env.getModuleIdxFor? current | continue
    let m := env.header.moduleNames[i.toNat]!
    if !#[`FloorFamily, `FloorCost, `Reach].contains m then continue
    let some body := (← getConstInfo current).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in [``floor_estimate, ``floor_payment, ``floor_space, ``floor_family, ``floor_count,
      ``step, ``Weighted.iterate, ``Transported.reach, ``Transported.joint_cost] do
    unless seen.contains name do throwError "Missing proof dependency {name}"
  for name in [``estimate, ``family] do
    if seen.contains name then throwError "Used the old translate selection via {name}"
  unless (← collectAxioms ``previous_price) == #[``propext, ``Classical.choice, ``Quot.sound] do
    throwError "Unexpected assumptions in floor comparison"
  logInfo "Checked the Hecke statement, translated rank iteration and reduced price"

end Inequality.Adaptive
