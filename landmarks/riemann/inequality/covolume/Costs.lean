noncomputable section
namespace Inequality.Covolume
open Real New

theorem completion_cost {n m t : ℕ} {b x : ℝ}
    (hb : 0 < b) (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (card : t = n + m) :
    (m : ℝ) * (2 * x ^ 2 * b ^ 2 + b) ≤ t * b := by
  have dim : (t : ℝ) = n + m := by exact_mod_cast card
  have few : (m : ℝ) ≤ 4 / b ^ 2 * t := by linarith
  calc
    _ ≤ 4 / b ^ 2 * t * (2 * x ^ 2 * b ^ 2 + b) :=
      mul_le_mul_of_nonneg_right few (by positivity)
    _ = t * (4 * (2 * x ^ 2 + b⁻¹)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left room (by positivity)

variable [Construction.Fields] {P : Parameters} (D : Data P)

theorem room (hl : 45 ≤ D.logB) : 4 * (2 * D.x₁ ^ 2 + D.b⁻¹) ≤ D.b := by
  let u := exp (D.logB / 2)
  have hu : 12 ≤ u := by unfold u; linarith [add_one_le_exp (D.logB / 2)]
  have small : D.x₁ ^ 2 ≤ u := by
    rw [Data.x₁, sq, ← exp_add]
    apply exp_le_exp.mpr
    linarith [D.logX₁_le_logB]
  have large : D.b = u * u := by rw [Data.b, show D.logB = D.logB / 2 + D.logB / 2 by ring, exp_add]
  have tiny := inv_le_one_of_one_le₀ (show 1 ≤ D.b by rw [large]; nlinarith)
  nlinarith

theorem two_charges (hl : 45 ≤ D.logB) :
    2 * D.b ≤ D.f * D.a * D.logB ^ 4 := by
  have hf : 1 ≤ (D.f : ℝ) := by
    exact_mod_cast (show 0 < D.f from Fintype.card_pos)
  have hx : 1 ≤ D.x := by
    rw [Data.x, D.exp_logX]
    exact_mod_cast (show 0 < D.natX by exact_mod_cast (exp_pos D.logX).trans_eq D.exp_logX)
  have hb : 0 < D.b := exp_pos _
  have ha : D.b ≤ D.a := by
    rw [D.cast_a]
    exact le_mul_of_one_le_left hb.le hx
  have h : 2 ≤ D.logB ^ 4 := by
    refine le_trans (b := (45 : ℝ)^4) (by norm_num) ?_
    gcongr
  rw [mul_comm 2]
  exact mul_le_mul (ha.trans (le_mul_of_one_le_left D.a_pos.le hf)) h zero_le_two (by positivity)

end Inequality.Covolume
end
