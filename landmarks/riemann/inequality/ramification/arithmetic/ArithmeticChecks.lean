import FromIntegralFrames
import PrincipalChecks

namespace Inequality.Ramification.Arithmetic
open Lean

run_cmd do
  let steps := #[``Projection.sourceOfArithmetic, ``Criterion.fromSource, ``supply,
    ``ColumnBounds.estimates, ``ColumnBounds.cost_sum, ``Contrast.source,
    ``Localize.gaugeSource, ``Localize.gauge_generator, ``Localize.gauge_translate,
    ``Localize.vector_height, ``Localize.vector_span, ``Localize.local_integral,
    ``FrameCost.frame_budget, ``FrameCost.conductor_sq, ``Pairing.short_bases,
    ``Pairing.short_improved, ``Pairing.field_span, ``Covering.short_span,
    ``Covering.covering, ``Pairing.dual_bound, ``Pairing.trace_test,
    ``Pairing.self_dual, ``Pairing.represent, ``Minimum.lower]
  let baseline ← IO.ofExcept <| Json.parse (include_str "source.json")
  PrincipalChecks.check ``Criterion.fromSource ``Projection.SourceEstimates
    ``Criterion.fromIntegralFrames ``Projection.ArithmeticEstimates ``Projection.arithmeticCost
    steps #[``Transported.pivot, ``Transported.pool_costs] baseline "arithmetic-frames.json"

end Inequality.Ramification.Arithmetic
