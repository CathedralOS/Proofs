import FromAdeles
import PrincipalChecks

namespace Inequality.Ramification
open Lean Quadratic.Level.Finite

run_cmd do
  let steps := #[``AdelicInputs.principal, ``Criterion.fromPrincipal, ``FiniteGroup.principalData,
    ``FiniteGroup.scaling, ``FiniteGroup.central, ``FiniteGroup.mem_chosen, ``FiniteGroup.mem_level,
    ``Congruence.subgroup, ``Congruence.mul, ``Congruence.scalar_iff,
    ``integral, ``diagonal_scaled_iff, ``scalar_chosen, ``separate, ``scalar_kernel,
    ``insert_kernel, ``scalar_away, ``integral_insert, ``regular]
  let baseline ← IO.ofExcept <| Json.parse (include_str "principal.json")
  PrincipalChecks.check ``Criterion.fromPrincipal ``Projection.PrincipalEstimates
    ``Criterion.fromAdeles ``Projection.AdelicEstimates ``Projection.adelicCost
    steps #[``Transported.unit_value] baseline "adelic.json"

end Inequality.Ramification
