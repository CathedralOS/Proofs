import ShortSpan
import Lean.Util.CollectAxioms

namespace Inequality.Covering
open Lean Submodule

/-- Balls of radius one cover the real line around this set. A cutoff
    less than two selects only the origin. -/
theorem diameter_needed (R : ℝ) (h : R < 2) :
    ∃ S : Set ℝ, (∀ u : ℝ, ∃ x ∈ S, ‖u - x‖ ≤ 1) ∧
      span ℝ {x ∈ S | ‖x‖ ≤ R} ≠ ⊤ := by
  refine ⟨{x | x = 0 ∨ 2 ≤ ‖x‖}, ?_, ?_⟩
  · intro u
    by_cases far : 2 ≤ ‖u‖
    · exact ⟨u, Or.inr far, by simp⟩
    rw [Real.norm_eq_abs, not_le, abs_lt] at far
    by_cases close : ‖u‖ ≤ 1
    · exact ⟨0, Or.inl rfl, by simpa using close⟩
    rw [Real.norm_eq_abs, not_le, lt_abs] at close
    rcases close with pos | neg
    · exact ⟨2, Or.inr (by norm_num), by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith⟩
    · exact ⟨-2, Or.inr (by norm_num), by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith⟩
  · have sub : span ℝ {x : ℝ | (x = 0 ∨ 2 ≤ ‖x‖) ∧ ‖x‖ ≤ R} ≤ ⊥ := by
      apply span_le.mpr
      rintro x ⟨hx, small⟩
      have zero := hx.resolve_right (not_le.mpr (small.trans_lt h))
      rw [zero]
      exact zero_mem _
    exact (eq_bot_iff.mpr sub).trans_ne bot_ne_top

run_cmd do
  for name in [``New.weak_transference, ``round_axis, ``covering, ``short_span,
      ``square_comparison, ``one_dimensional, ``diameter_needed] do
    let axioms ← collectAxioms name
    unless axioms.all #[``Classical.choice, ``Quot.sound, ``propext].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  logInfo "Checked covering, strict improvement, span and diameter obstruction"

end Inequality.Covering
