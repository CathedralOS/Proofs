-- Appended to RowRemoval.lean so the private induction is visible here.
namespace Inequality.Divisibility.Colength
open Lean

run_meta do
  for (caller, step) in [(``Inequality.Divisibility.Colength.discard, ``clear_rows),
                         (``clear_rows, ``Transported.shear_row)] do
    let some body := (← getConstInfo caller).value? (allowOpaque := true)
      | throwError "missing proof of {caller}"
    unless body.getUsedConstantsAsSet.contains step do
      throwError "{caller} bypassed {step}"
    let axioms ← collectAxioms caller
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms in {caller}"
    IO.println s!"verified {caller} uses {step} with {axioms}"

end Inequality.Divisibility.Colength
