import FromMinors
import MinorChecks
import PrincipalChecks

namespace Inequality.Ramification.Arithmetic
open Lean Divisibility.Minors Divisibility.Colength

run_cmd do
  for name in #[``one_short, ``two_succeed] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  let steps := #[``Projection.presentationOfMinors, ``Criterion.fromPresentation,
    ``present, ``Localize.awayOfFrames, ``Localize.clear_iff, ``Localize.divided_columns,
    ``certificates, ``identityCertificate, ``LocalTests.certificate, ``feasible,
    ``Divisibility.Minors.criterion, ``attainable, ``necessary, ``det_bound, ``of_unit_bound]
  let baseline ← IO.ofExcept <| Json.parse (include_str "presentation.json")
  PrincipalChecks.check ``Criterion.fromPresentation ``Projection.PresentationEstimates
    ``Criterion.fromMinors ``Projection.MinorEstimates ``Projection.minorCost
    steps #[``Transported.entry_bound, ``Transported.maximal_inverse] baseline "minors.json"

end Inequality.Ramification.Arithmetic
