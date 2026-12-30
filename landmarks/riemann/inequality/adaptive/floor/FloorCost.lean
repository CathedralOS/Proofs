import FloorFamily
import AdaptiveCost

noncomputable section
namespace Inequality.Adaptive
open New Real Module Adic Adic.Ratios Threshold

variable {s t : ℕ} {W : System s t} {f : Family t} {P : Parameters}
  {fields : Construction.Fields} {D : @Data P fields}

theorem floor_space (hl : 45 ≤ D.logB) :
    32 * precision D * exp (precision D) ^ 2 ≤ D.b ^ 2 := by
  have hp := Threshold.large D hl
  have weight : 32 * precision D ≤ exp (precision D + 32) := by
    rw [exp_add, mul_comm]
    exact mul_le_mul (by linarith [add_one_le_exp (precision D)])
      (by linarith [add_one_le_exp 32]) (by norm_num) (exp_pos _).le
  refine (mul_le_mul_of_nonneg_right weight (sq_nonneg _)).trans ?_
  rw [sq, sq, Data.b, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  unfold precision at hp ⊢
  linarith [D.logX₁_le_logB]

theorem floor_payment (hl : 45 ≤ D.logB) {e : ℝ} (hb : 2 * D.b ≤ e) :
    5 * e + 8 * e + 2 * D.b + 2 * (2 * precision D) * e ≤
    (1 - 4 / exp (precision D) ^ 2) * ((4 * precision D + 15) * e) := by
  have he : 0 ≤ e := by linarith [show 0 < D.b from exp_pos _]
  linarith only [payment hl hb, show 0 ≤ 4 / exp (precision D) ^ 2 * e by positivity]

theorem floor_estimate (inputs : Hecke.Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (4 * precision D + 15) * (D.f * D.a * D.logB ^ 3) := by
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := Threshold.large D hl
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  have pp : 0 ≤ precision D := by linarith
  cases inputs with
  | intro action d full primes vectors estimates system =>
    have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
    have bounds := (tight system hl).estimates hm.ne' (exp_pos _).le (Ratios.budget D hl)
    have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
      estimates (Short.five D hl)
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Adaptive.floor_family (by linarith : 2 ≤ D.b)
      (by linarith : 45 ≤ precision D) (floor_space hl) witness
    have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
    refine Covolume.compareFamily (W := f.system W) (L := precision D) (by linarith)
      (show 0 ≤ 5 * e by positivity) ht (completion D hl) short (bounds.bounds d) u many
      (Divisibility.fullIndex d.data) ?_ (by positivity) (floor_payment hl hb)
    change 2 * (u.card * (d.full * e)) ≤ _
    linarith only [cost]

/-- Restore the earlier statement verbatim for a dependency comparison. -/
theorem previous_price (inputs : Hecke.Inputs D W f) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ (4 * precision D + 23) * (D.f * D.a * D.logB ^ 3) := by
  have pos : 0 ≤ D.logB := by linarith
  exact (floor_estimate inputs hl).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

end Inequality.Adaptive
end
