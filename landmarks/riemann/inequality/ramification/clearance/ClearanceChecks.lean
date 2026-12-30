import FrameClearance
import DividedColumns

namespace Inequality.Ramification.Localize
open Lean Divisibility.Colength

run_cmd do
  for n in #[``clear_iff, ``awayOfFrames, ``divided_columns, ``clearedValues, ``Cleared.scale] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axioms}"
  for (root, needed) in [(``clear_iff, ``inclusion_iff), (``clear_iff, ``Cleared.scale),
      (``divided_columns, ``numerator_value), (``divided_columns, ``Cleared.scale)] do
    let some body := (← getConstInfo root).value? (allowOpaque := true)
      | throwError "Missing body for {root}"
    unless body.getUsedConstantsAsSet.contains needed do
      throwError "{root} bypassed {needed}"

end Inequality.Ramification.Localize
