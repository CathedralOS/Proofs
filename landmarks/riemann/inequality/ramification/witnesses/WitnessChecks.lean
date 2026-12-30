import FromWitnesses
import PrincipalChecks

namespace Inequality.Ramification.Arithmetic
open Lean Adic.Metrics Divisibility.Minors

run_cmd do
  let extra := #[``Transported.exchange_entry, ``Transported.exchange_budget,
    ``Transported.trace_constant, ``Transported.trace_shifted, ``Transported.trace_pack,
    ``Transported.trace_advance, ``Transported.triangular]
  let steps := #[``Projection.selectedOfWitnesses, ``Witnesses.selected,
    ``Tower.Auxiliary.pivot_iff, ``exchange_iff, ``Pivot.paid, ``Pivot.maximum, ``scaled_det,
    ``TraceData.rallis, ``Traces.matched, ``Traces.charpoly, ``Traces.jacobi, ``Traces.recurrence,
    ``Criterion.fromSelected, ``Adic.Pairing.selectedTwists, ``Rallis.volume]
  let baseline ← IO.ofExcept <| Json.parse (include_str "two-twists.json")
  PrincipalChecks.check ``Criterion.fromSelected ``Projection.SelectedBounds
    ``Criterion.fromWitnesses ``Projection.WitnessBounds ``Projection.pairCost
    steps extra baseline "witnesses.json"

end Inequality.Ramification.Arithmetic
