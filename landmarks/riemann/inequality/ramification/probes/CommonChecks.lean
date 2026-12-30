import InfiniteBound
import JointProbes
import Lean.Util.CollectAxioms

namespace Inequality.Divisibility.Minors
open Lean Adic.Metrics

run_cmd do
  for n in #[``Transported.row_term, ``Transported.row_span] do
    unless (← collectAxioms n).isEmpty do throwError "Unexpected axiom in {n}"
  for n in #[``nonsingular, ``compress, ``infinite_criterion, ``finite_tests, ``Tower.intersection,
      ``Tower.localTests] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axioms}"
  for (n, needed) in [(``compress, ``Transported.row_span), (``all_rows, ``compress),
      (``infinite_criterion, ``all_rows), (``infinite_criterion, ``restrict_bound),
      (``Tower.intersection, ``finite_tests), (``Tower.separates, ``Tower.probe_separates),
      (``Tower.localTests, ``Tower.intersection)] do
    let some body := (← getConstInfo n).value? (allowOpaque := true)
      | throwError "Missing body for {n}"
    unless body.getUsedConstantsAsSet.contains needed do
      throwError "No direct path from {n} to {needed}"
  logInfo "Checked discrete selection and the infinite family criterion"

end Inequality.Divisibility.Minors
