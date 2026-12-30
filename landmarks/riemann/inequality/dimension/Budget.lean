
noncomputable section
namespace Inequality.Covolume
open Real

-- In the shared dimension the index charge is halved. The rest of the
-- error fits in half the old allowance because 2b ≤ e.
theorem budget10 {L e : ℝ} (hl : 45 ≤ L) (hb : 2 * exp L ≤ e) :
    2 * (L * e) + 2 * exp L + 4 * (2 * L - 1 / 2) * e ≤
      (1 - 4 / exp L ^ 2) * (10 * (L * e)) := by
  have he : 0 ≤ e := by linarith [exp_pos L]
  linarith only [hb, Spread.budget20 hl he]

-- Lowering only the coefficient cannot pay this budget, even for e ≫ b.
theorem budget9Fails {L e : ℝ} (hl : 45 ≤ L) (he : 0 < e) :
    (1 - 4 / exp L ^ 2) * (9 * (L * e)) <
      2 * (L * e) + 2 * exp L + 4 * (2 * L - 1 / 2) * e := by
  have pos : 0 < L := by linarith
  apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  linarith only [mul_le_mul_of_nonneg_right hl he.le, he, exp_pos L]

end Inequality.Covolume
end
