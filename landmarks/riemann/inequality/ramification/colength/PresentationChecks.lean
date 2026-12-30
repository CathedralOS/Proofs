import FromPresentation
import PrincipalChecks

namespace Inequality.Ramification.Arithmetic
open Lean Divisibility.Colength

run_cmd do
  let steps := #[``Projection.arithmeticOfPresentation, ``Criterion.fromIntegralFrames,
    ``supply_lift, ``buildLift, ``normalized_range, ``Localize.free_comap, ``Localize.source_free,
    ``Localize.gauge_free, ``realize, ``bounded, ``for_basis, ``pivots, ``Adic.divides_iff,
    ``Divisibility.Colength.extend, ``Divisibility.Colength.append, ``take_first,
    ``Divisibility.Colength.discard]
  let baseline ← IO.ofExcept <| Json.parse (include_str "arithmetic-frames.json")
  PrincipalChecks.check ``Criterion.fromIntegralFrames ``Projection.ArithmeticEstimates
    ``Criterion.fromPresentation ``Projection.PresentationEstimates ``Projection.presentationCost
    steps #[``Transported.shear_row] baseline "presentation.json"

end Inequality.Ramification.Arithmetic
