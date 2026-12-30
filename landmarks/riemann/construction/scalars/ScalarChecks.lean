import ChosenLevel
import FractionChecks
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Finite
open New NumberField Lean
attribute [local instance] residueClass

/-- A bad denominator can make the cross difference divisible by N
    although the actual finite scalar is outside the principal level. -/
theorem false_positive {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (fields cutoff)) :
    ∃ (z : fractions D) (a b : O D), b ≠ 0 ∧ z.val.val * b.val = a.val ∧
      a - b ∈ modulus D ∧ (localScalar D z).val - 1 ∉ scaled (E D) (n D).val := by
  obtain ⟨z, a, b, hn, e, h, ne⟩ := bad_denominator D
  exact ⟨z, a, b, hn, e, h, fun mem => ne ((scalar_kernel D z).mp mem)⟩

run_cmd do
  unless (← collectAxioms ``Transported.unit_value).isEmpty do
    throwError "Unexpected axiom in the valuation proof"
  for name in [``scalar_at, ``scalar_away, ``scalar_lift, ``scalar_chosen,
      ``scalar_kernel, ``false_positive] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"

end Quadratic.Level.Finite
