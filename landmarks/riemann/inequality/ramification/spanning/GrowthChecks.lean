import Growth
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Spanning

/-- A line in the rational plane attains the rank-one bound at m = 2.
    Distinct residues by themselves cannot imply spanning. -/
theorem line : ∃ S : Set (ℚ × ℚ), Nat.card S = 2 ^ (2 - 1 : ℕ) ∧
    Submodule.span ℚ S ≠ ⊤ := by
  let S : Set (ℚ × ℚ) := {(0, 0), (1, 0)}
  refine ⟨S, ?_, ?_⟩
  · rw [Nat.card_coe_set_eq]
    exact Set.ncard_pair (by simp)
  · have le : Submodule.span ℚ S ≤ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by
      apply Submodule.span_le.mpr
      intro v hv
      rcases hv with rfl | hv
      · rfl
      · rw [Set.mem_singleton_iff] at hv
        rw [hv]
        rfl
    intro eq
    rw [eq] at le
    have absurd : (1 : ℚ) = 0 := le (show ((0, 1) : ℚ × ℚ) ∈ ⊤ from trivial)
    exact one_ne_zero absurd

open Lean in
run_cmd do
  for name in [``span_count, ``rank_drop, ``inside_span, ``count_by_rank, ``proper_count,
      ``short_of_many, ``beats_proper, ``of_growth, ``line] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked the rank bound, strict threshold and spanning from growth"

end Inequality.Ramification.Spanning
