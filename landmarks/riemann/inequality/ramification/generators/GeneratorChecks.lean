import ArithmeticSource
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Symmetric
open Lean

run_cmd do
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``shortSource false modules
  for n in [``arithmetic_size, ``chart_mass, ``arithmetic_stable, ``scalar_stable,
      ``vector_mem, ``vector_span, ``generator_mem, ``generator_span, ``from_representatives,
      ``height_le, ``height_eq, ``section_sq, ``change_point, ``twist_action, ``twist_entry,
      ``twist_scale, ``conjugate_scale, ``mass_under_twist, ``count_bound, ``arithmetic_embedding,
      ``Transported.joint_preimage] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in [``shortSource, ``height_eq, ``twisted_isometry, ``loose_denominator] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified arithmetic generators, twisted norms, denominator test and dependencies"

end Inequality.Ramification.Symmetric
