-- Appended to the interval argument from Secants.lean.
open Lean in
run_meta do
  for (start, step) in [(``nonzero, ``Transported.average_nonzero),
      (``Transported.average_nonzero, ``Transported.return_from_secant)] do
    let some body := (← getConstInfo start).value? (allowOpaque := true)
      | throwError "missing proof of {start}"
    unless body.getUsedConstantsAsSet.contains step do
      throwError "{start} bypassed {step}"
    let axioms ← collectAxioms start
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms in {start}"
    IO.println s!"verified {start} uses {step} with {axioms}"

/-- On a zero-length interval, the chord equation alone permits zero velocity. -/
example (φ : _root_.Flow ℝ ℂ) (z : ℂ) :
    (∀ u ∈ Ioc (0 : ℝ) 0, φ u z ≠ z) ∧
    (∀ t : ℝ, (0 : ℝ) • (0 : ℂ) = φ (t + 0) z - φ t z) ∧
    ¬ (∀ u ∈ Icc (0 : ℝ) 0, (0 : ℂ) ≠ 0) := by
  simp

end Poincare.Secants
