import Realize

namespace Quadratic.Challenge
open Lean

-- Check the full type. A set of dependency names alone would also accept
-- a conjunction with the same terms in a different order.
private def statement : Prop :=
  (∃ cutoff : New.Parameters → ℝ, @Projection.LocalEstimates (fields cutoff)) →
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine

run_cmd do
  let target ← getConstInfo ``Criterion.fromQuadratic
  let some expected := (← getConstInfo ``statement).value?
    | throwError "Missing quadratic proof challenge"
  unless target.levelParams.isEmpty && target.type == expected do
    throwError "Changed cutoff, field data or endpoint statement"

end Quadratic.Challenge
