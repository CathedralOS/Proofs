import FromBounded
import PrincipalChecks

namespace Inequality.Ramification
open Lean Denominators Quadratic.Level.Finite

run_cmd do
  let steps := #[``BoundedInputs.unitary, ``Criterion.fromUnitary, ``finite_points,
    ``representatives, ``inverse, ``star_integral, ``Denominators.count, ``Representatives.count,
    ``Representatives.finite, ``Representatives.separates, ``Representatives.equivalent,
    ``Representatives.weaken, ``defect, ``product, ``finite_quotient, ``card_quotient,
    ``residueEquiv, ``reduce_zero_iff]
  let baseline ← IO.ofExcept <| Json.parse (include_str "unitary.json")
  PrincipalChecks.check ``Criterion.fromUnitary ``Projection.UnitaryEstimates
    ``Criterion.fromBounded ``Projection.BoundedEstimates ``Projection.boundedCost
    steps #[``Transported.clear_product] baseline "bounded.json"
  let axioms ← collectAxioms ``one_power_fails
  unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms in denominator control"

end Inequality.Ramification
