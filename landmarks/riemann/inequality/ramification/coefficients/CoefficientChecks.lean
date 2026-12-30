import FormDimension
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Coefficients
open Lean

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``standard_forms false mods
  for n in [``Grid.class_number, ``Grid.finite, ``dimension, ``preserves, ``faithful,
      ``Transported.norm_image, ``Transported.recover_image] do
    unless used.contains n do throwError "Missing dependency on {n}"
  for n in [``standard_forms, ``zero_dimensional, ``dimension_bounds] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Checked the faithful action, mass preservation, dimension bounds and zero case"

end Inequality.Ramification.Coefficients
