import BalancedHilbert
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Balanced
open Module Short Lean

/-- Divisibility bounds the index by a positive integer. In particular
    the zero convention for infinite index cannot satisfy our bound. -/
theorem positive_index {P : New.Parameters} {cutoff : New.Parameters → ℝ}
    (D : @New.Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @New.Data.logB P (Quadratic.fields cutoff) D) :
    0 < (differencesImage D hl).relIndex (balancedForms D hl) := by
  let _ := Quadratic.fields cutoff
  exact Nat.pos_of_dvd_of_pos (source_index D hl).2
    (pow_pos (pow_pos (Nat.sub_pos_of_lt D.N_prime.one_lt) _) _)

/-- For the order-two sign action on the integers, 1 is balanced but
    every integral difference is even. The index bound is sharp here. -/
theorem sign_obstruction :
    let A := -(1 : End ℂ ℂ)
    A ^ 2 = 1 ∧ cycleSum 2 A 1 = 0 ∧
    (∀ m : ℤ, differences [A] (m : ℂ) ≠ 1) ∧ differences [A] (1 : ℂ) = 2 := by
  dsimp only
  refine ⟨by simp, by simp [cycleSum, Finset.sum_range_succ], ?_, by norm_num [differences]⟩
  intro m eq
  have h : (m : ℂ) + m = 1 := by simpa [differences] using eq
  have : m + m = 1 := by exact_mod_cast h
  omega

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``source_fraction false mods
  for n in [``source_rank, ``source_span, ``part_rank, ``span_rank_bound, ``projection_bound,
      ``difference_image, ``difference_mem, ``Symmetric.form_span, ``Symmetric.integral_rank,
      ``Symmetric.scalar_stable, ``Contrast.fraction, ``Transported.joint_preimage,
      ``Transported.pivot] do
    unless used.contains n do throwError "No proof path to {n}"
  let (index, _, _) ← ShortChecks.follow ``source_index false mods
  for n in [``scaled_preimage, ``cumulative_mem, ``residue_multiple, ``difference_index] do
    unless index.contains n do throwError "No index proof path to {n}"
  for name in [``source_fraction, ``hilbert_span, ``source_free, ``source_closed,
      ``source_index, ``positive_index, ``sign_obstruction] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked the span, rank and difference index of balanced integral forms"

end Inequality.Ramification.Balanced
