import FromForms
import PrincipalChecks

namespace Inequality.Ramification
open Lean

run_cmd do
  let steps := #[``FormInputs.frames, ``Criterion.fromFrames, ``Grid.short_bases, ``Grid.full_growth,
    ``Grid.lower, ``Grid.close, ``Grid.height, ``Grid.injective, ``Grid.size,
    ``Images.collision, ``Images.small_image, ``Images.product_le, ``Images.reduced_adjoint,
    ``Images.reduced_mul, ``Quadratic.Level.Adjoint.card_conjugate_transpose,
    ``Quadratic.Level.Adjoint.primitive_residues, ``Quadratic.Level.Finite.clear_family,
    ``Spanning.of_growth, ``Spanning.short_of_many, ``Spanning.proper_count, ``Spanning.rank_drop,
    ``Spanning.span_count, ``Spanning.beats_proper, ``Minimum.lower, ``Minimum.extract,
    ``Frames.bounded, ``Denominators.count]
  let baseline ← IO.ofExcept <| Json.parse (include_str "frames.json")
  PrincipalChecks.check ``Criterion.fromFrames ``Projection.FrameEstimates
    ``Criterion.fromForms ``Projection.FormEstimates ``Projection.formCost
    steps #[``Transported.observe, ``Transported.recover_image] baseline "forms.json"
  for name in [``Grid.finite, ``Grid.uniform, ``Grid.class_number] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Verified finite class set and simultaneous bound without a short basis assumption"

end Inequality.Ramification
