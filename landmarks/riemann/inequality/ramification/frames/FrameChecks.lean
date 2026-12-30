import FromFrames
import LowerBound
import PrincipalChecks

namespace Inequality.Ramification
open Lean

run_cmd do
  let steps := #[``FrameInputs.bounded, ``Criterion.fromBounded, ``Frames.bounded,
    ``Frames.compare, ``Frames.bound, ``Frames.clear_models, ``Frames.clears_mul,
    ``Frames.integral_square, ``Frames.integral_gram, ``Frames.rational_clear,
    ``Quadratic.Level.Height.finite_elements, ``Quadratic.Level.Height.clear,
    ``Denominators.count, ``Denominators.inverse]
  let baseline ← IO.ofExcept <| Json.parse (include_str "bounded.json")
  PrincipalChecks.check ``Criterion.fromBounded ``Projection.BoundedEstimates
    ``Criterion.fromFrames ``Projection.FrameEstimates ``Projection.frameCost
    steps #[``Transported.gram_right, ``Transported.replace_frame] baseline "frames.json"
  let axioms ← collectAxioms ``Frames.one_le
  unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms in short basis control"

end Inequality.Ramification
