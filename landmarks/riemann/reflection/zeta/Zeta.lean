import Statements
import Receive

/-! Apply the saved reflection proof at modulus one. The gamma and zeta
identities follow New/Main.lean in the pinned readable edition.
Copyright 2026 Anthropic, PBC. Apache-2.0. -/

open Lean in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.reflect_zero)] (include_str "reflection.json")
  unless (← collectAxioms `Transported.reflect_zero).isEmpty do
    throwError "unexpected axioms in reflection"

open Complex

namespace Conditional

theorem zeta (right : DirichletLNonvanishingRightOfHalf) : RiemannZetaZerosOnLine := by
  intro s zero nontrivial away
  have upper (z : ℂ) (hz : z ≠ 1) (vanish : riemannZeta z = 0) : z.re ≤ 1 / 2 :=
    le_of_not_gt fun gt => right 1 1 z gt (.inr hz) (by simpa using vanish)
  refine Transported.reflect_zero (riemannZeta s = 0)
    (s ≠ 0 ∧ riemannZeta s = 0) (s ≠ 0 ∧ completedRiemannZeta s = 0)
    (1 - s ≠ 1 ∧ completedRiemannZeta (1 - s) = 0)
    (1 - s ≠ 1 ∧ riemannZeta (1 - s) = 0)
    (s.re ≤ 1 / 2) ((1 - s).re ≤ 1 / 2) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ zero
  · intro vanish
    exact ⟨by grind [riemannZeta_zero], vanish⟩
  · rintro ⟨hs, vanish⟩
    have gamma : Gammaℝ s ≠ 0 := by
      intro pole
      obtain ⟨_ | n, rfl⟩ := Gammaℝ_eq_zero_iff.1 pole <;> grind
    exact ⟨hs, by simpa [riemannZeta_def_of_ne_zero hs, gamma] using vanish⟩
  · rintro ⟨hs, vanish⟩
    exact ⟨by simpa using hs, by rw [completedRiemannZeta_one_sub, vanish]⟩
  · rintro ⟨hs, vanish⟩
    exact ⟨hs, by simp [riemannZeta_def_of_ne_zero (sub_ne_zero.2 away.symm), vanish]⟩
  · exact fun h => upper _ away h.2
  · exact fun h => upper _ h.1 h.2
  · intro left reflected
    rw [sub_re, one_re] at reflected
    linarith

open Lean in
run_meta do
  let .thmInfo proof ← getConstInfo ``zeta | throwError "missing zeta proof"
  unless proof.value.getUsedConstantsAsSet.contains ``Transported.reflect_zero &&
      (← collectAxioms ``zeta) == #[`propext, `Classical.choice, `Quot.sound] do
    throwError "unexpected reflection dependencies"
  IO.println "Checked zeta reflection from the right half-plane."

end Conditional
