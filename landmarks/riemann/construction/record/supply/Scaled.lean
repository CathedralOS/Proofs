import Projected

namespace Projection

theorem scaled : Estimate.Existence Realized := available @Supply.records

/-- The upstream analytic inequality is still an explicit input. -/
theorem conditional (bound : Main) : Estimate.Existence Realized ∧ Estimate.Star Realized :=
  ⟨scaled, starBound bound⟩

open Lean in
run_meta do
  let .thmInfo info ← getConstInfo ``scaled | throwError "missing existence proof"
  let calls := info.value.getUsedConstantsAsSet
  unless calls.contains ``Supply.records && calls.contains ``available &&
      !calls.contains ``New.eventually_exists_data do throwError "missing reconstructed supply"
  for name in [``scaled, ``remainder, ``population, ``conditional] do
    unless (← collectAxioms name) == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected assumptions in {name}"
    IO.println s!"Checked {name}"

end Projection
