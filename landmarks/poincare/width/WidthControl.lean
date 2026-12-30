import WidthBarrier
import EventTimes
import Mathlib.Tactic.LinearCombination

namespace Poincare.Width
open Set Filter Real
open scoped Topology
noncomputable section

def level (c A : ℝ) : ℝ := c ^ (1 / 4 : ℝ) + A / (8 * π * c ^ (3 / 4 : ℝ))

def envelope (c A : ℝ) : ℝ → ℝ := barrier c (8 * π * level c A) 0

variable {c A H : ℝ}

theorem factor (x : ℝ) (hx : 0 < x) : x ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) = x := by
  rw [← Real.rpow_add hx]
  norm_num

theorem factored {t : ℝ} (ht : 0 < t + c) :
    envelope c A t = (level c A - (t + c) ^ (1 / 4 : ℝ)) *
      (8 * π * (t + c) ^ (3 / 4 : ℝ)) := by
  unfold envelope barrier
  rw [sub_mul]
  have e := factor (t + c) ht
  linear_combination 8 * π * e

theorem initial (hc : 0 < c) : envelope c A 0 = A := by
  rw [factored (by simpa using hc), zero_add, level, add_sub_cancel_left,
    div_mul_cancel₀ _ (by positivity)]

theorem terminal_iff (hc : 0 < c) (hA : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ envelope c A t ↔ t ≤ extinctionThreshold c A := by
  have pos : 0 < t + c := add_pos_of_nonneg_of_pos ht hc
  have fourth : ((t + c) ^ (1 / 4 : ℝ)) ^ 4 = t + c := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow pos.le (by norm_num : (4 : ℕ) ≠ 0)
  have hl : 0 ≤ level c A := by unfold level; positivity
  have hp : 0 < 8 * π * (t + c) ^ (3 / 4 : ℝ) := by positivity
  rw [factored pos, mul_nonneg_iff_of_pos_right hp, sub_nonneg]
  change _ ↔ t ≤ level c A ^ 4 - c
  rw [le_sub_iff_add_le]
  conv_rhs => rw [← fourth, pow_le_pow_iff_left₀ (by positivity) hl (by norm_num)]

theorem horizon {n : ℕ} (time : Fin (n + 1) → ℝ) (zero : time 0 = 0)
    (increasing : StrictMono time) (bounded : ∀ i, time i ≤ H) {W : ℝ → ℝ}
    (record : ScalarComparisonHypotheses c H (range (fun i : Fin n => time i.succ)) W)
    (start : W 0 ≤ A) : H ≤ extinctionThreshold c A := by
  have bound : W H ≤ envelope c A H := by
    refine propagate time zero increasing bounded (fun x => W x ≤ envelope c A x)
      (by rw [initial record.c_pos]; exact start) ?_
    exact fun _ _ ha hab hb clear => slab record ha hab hb clear
  exact (terminal_iff record.c_pos
    ((record.nonneg 0 ⟨le_rfl, record.horizon_pos.le⟩).trans start) record.horizon_pos.le).mp
    ((record.nonneg H ⟨record.horizon_pos.le, le_rfl⟩).trans bound)

/-- The time bound is sharp for the scalar data alone. An equality solution
    survives precisely up to the threshold, on a history with no events. -/
theorem sharp (hc : 0 < c) (hA : 0 ≤ A) (hH : 0 < H)
    (le : H ≤ extinctionThreshold c A) :
    ScalarComparisonHypotheses c H ∅ (envelope c A) ∧ envelope c A 0 = A := by
  have d (x : ℝ) (hx : 0 ≤ x) := derivative (add_pos_of_nonneg_of_pos hx hc)
    (8 * π * level c A) 0
  refine ⟨⟨hc, hH, finite_empty, empty_subset _, ?_, ?_, ?_, ?_, ?_⟩, initial hc⟩
  · exact fun x hx => (terminal_iff hc hA hx.1).mpr (hx.2.trans le)
  · exact fun x hx _ => (d x hx.1).continuousAt.continuousWithinAt
  · exact fun x hx => (d x hx.1).continuousAt.continuousWithinAt
  · simp
  intro x hx _ ε hε
  have t := hasDerivAt_iff_tendsto_slope.mp (d x hx.1)
  rw [zero_div, add_zero] at t
  exact (t.mono_left (nhdsWithin_mono _ fun _ hy => ne_of_gt hy)).eventually
    (Iic_mem_nhds (lt_add_of_pos_right _ hε))

/-- info: 'Poincare.Width.horizon' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms horizon

/-- info: 'Poincare.Width.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sharp

end
end Poincare.Width
