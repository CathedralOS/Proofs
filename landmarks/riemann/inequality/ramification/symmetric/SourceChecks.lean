import FromSource
import PurePowers
import PrincipalChecks

namespace Inequality.Ramification.Symmetric
open Lean

run_cmd do
  let steps := #[``Projection.formsOfSource, ``Criterion.fromForms, ``Weights.index_pos,
    ``source_mass, ``sourceAction, ``Coefficients.preserves, ``Coefficients.atEmbedding,
    ``enumerate, ``factor, ``Weights.complexAt, ``Weights.degree, ``Weights.symEquiv,
    ``relabel, ``productAction, ``tensor_mul, ``symPower, ``compressed_mul, ``compressed_adjoint,
    ``invariant, ``orbit, ``label_perm, ``onto, ``projects, ``orthonormal, ``isometry]
  let baseline ← IO.ofExcept <| Json.parse (include_str "forms.json")
  PrincipalChecks.check ``Criterion.fromForms ``Projection.FormEstimates
    ``Criterion.fromSource ``Projection.SourceEstimates ``Projection.sourceCost
    steps #[``Transported.intertwine] baseline "source.json"
  for name in [``source_dimension, ``source_bounds, ``pure_entry, ``mixed_size] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked symmetric powers, normalized columns, source dimension and mass"

end Inequality.Ramification.Symmetric
