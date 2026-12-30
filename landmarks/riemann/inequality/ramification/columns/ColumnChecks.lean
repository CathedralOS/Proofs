import FromColumns
import PrincipalChecks

namespace Inequality.Ramification.ColumnBounds
open Lean

/-- Two identical columns in a one-dimensional target. Omitting
    the dimension multiplier fails even for the identity Gram matrix. -/
theorem factor_needed :
    ¬ (∀ x y : ℝ, (x + y) ^ 2 ≤ x ^ 2 + y ^ 2) := by
  intro h
  have impossible := h 1 1
  norm_num at impossible

run_cmd do
  let steps := #[``Projection.sourceOfColumns, ``Criterion.fromSource, ``assemble, ``model,
    ``estimates, ``Integral.inside, ``unit_integral, ``unit_size, ``coeff_bound, ``expansion,
    ``cost_sum, ``Contrast.source, ``Contrast.actual_norm, ``Contrast.stable, ``Contrast.fraction,
    ``Contrast.determine, ``Contrast.omitted]
  let baseline ← IO.ofExcept <| Json.parse (include_str "source.json")
  PrincipalChecks.check ``Criterion.fromSource ``Projection.SourceEstimates
    ``Criterion.fromColumns ``Projection.ColumnEstimates ``Projection.columnCost
    steps #[``Transported.pivot] baseline "columns.json"

end Inequality.Ramification.ColumnBounds
