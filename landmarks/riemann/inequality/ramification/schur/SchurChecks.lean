import SchurAction
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Symmetric
open Lean

run_cmd do
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``schurAction false modules
  for step in [``schur_mul, ``source_unique, ``source_gram, ``local_gram, ``gram_eq, ``raw_gram,
      ``source_stable, ``local_stable, ``schur_iff, ``minor_entry, ``filling_eq, ``raw_iff,
      ``Weights.SingleRow.extract_polynomial, ``Weights.SingleRow.polynomial_eq,
      ``compressed_mul, ``Transported.intertwine] do
    unless used.contains step do throwError "Missing dependency on {step}"
  for name in [``schurAction, ``source_isometry, ``source_unique, ``scale_squared, ``coordinates,
      ``coefficient, ``mixed_gram_ne_one] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked the unique filling action, diagonal normalization and weighted isometry"

end Inequality.Ramification.Symmetric
