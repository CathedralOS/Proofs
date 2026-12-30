import FrameBudget
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.FrameCost
open Lean

/-- Enlarging the number of factors fails for a cost below one. -/
theorem cannot_drop_lower :
    ¬ (∀ x : ℝ, 0 ≤ x → x ^ 1 ≤ x ^ 2) := by
  intro h
  have bad := h (1/2) (by norm_num)
  norm_num at bad

run_cmd do
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (frame, _, _) ← ShortChecks.follow ``frame_budget false modules
  let (common, _, _) ← ShortChecks.follow ``denominator_budget false modules
  for n in [``Transported.pool_costs, ``pool, ``degree_le, ``Weights.scale_precise] do
    unless frame.contains n && common.contains n do throwError "Missing dependency {n}"
  for n in [``places, ``conductor_sq, ``frame_charge, ``radius_bound, ``width_le] do
    unless frame.contains n do throwError "Missing frame step {n}"
  unless (← collectAxioms ``Transported.pool_costs).isEmpty do throwError "Axiom in saved term"
  for n in [``frame_budget, ``denominator_budget, ``conductor_mem, ``cannot_drop_lower] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms in {n}: {axioms}"
  logInfo "Verified frame and denominator budgets through the saved cost proof"

end Inequality.Ramification.FrameCost
