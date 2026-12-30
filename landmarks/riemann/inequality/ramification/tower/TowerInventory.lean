import FromTower
import InfiniteBound
import PrincipalChecks

namespace Inequality.Ramification.Arithmetic
open Lean Divisibility.Minors Adic.Metrics

run_cmd do
  for n in #[``all_rows, ``infinite_criterion] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axioms}"
  let steps := #[``Projection.minorsOfTower, ``Criterion.fromMinors,
    ``Realized.tested, ``Tower.localTests, ``Tower.intersection, ``Tower.probe_iff,
    ``Tower.probe_separates, ``Tower.Auxiliary.detectAt, ``TowerPresentation.hecke,
    ``Tower.Inputs.realize, ``TowerPresentation.size, ``Tower.pairing, ``Rallis.volume,
    ``finite_tests, ``compress, ``nonsingular, ``exists_basis, ``restrict_bound]
  let baseline ← IO.ofExcept <| Json.parse (include_str "minors.json")
  PrincipalChecks.check ``Criterion.fromMinors ``Projection.MinorEstimates
    ``Criterion.fromTower ``Projection.TowerBounds ``Projection.towerCost
    steps #[``Transported.row_term, ``Transported.row_span] baseline "tower.json"

end Inequality.Ramification.Arithmetic
