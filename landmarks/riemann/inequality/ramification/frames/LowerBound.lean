import ShortFrames

noncomputable section
namespace Inequality.Ramification.Frames
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- Even at the identity translate, every rational basis in the
    lattice has an entry with some conjugate of absolute value ≥ 1. -/
theorem one_le (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    {B : ℝ} (frames : ShortBases D B) : 1 ≤ B := by
  obtain ⟨Y, integral, small⟩ := frames 1
  rw [inv_one] at integral
  change Integral ((1 : Matrix _ _ (A D)) * Y.val.map (embed D)) at integral
  rw [one_mul] at integral
  by_contra! lt
  have zero : Y.val = 0 := by
    ext i j
    obtain ⟨a, ha⟩ := (diagonal_iff (E D) (Y.val i j)).mp (integral i j)
    by_cases h : a = 0
    · rw [ha, h]
      rfl
    obtain ⟨σ, hs⟩ := NumberField.exists_conjugate_one_le_norm h
    have hi := small σ i j
    rw [ha] at hi
    exact (lt.not_ge (hs.trans hi)).elim
  have eq := Y.mul_inv
  rw [zero, zero_mul] at eq
  let i : Fin (width D) := ⟨0, width_pos D hl⟩
  have absurd := congrArg (fun M => M i i) eq
  simp at absurd

end Inequality.Ramification.Frames
end
