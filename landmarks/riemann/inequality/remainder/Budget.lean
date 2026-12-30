noncomputable section
namespace Inequality.Covolume
open Real New

-- Keep b separate until after selection. The inverse scale and the
-- auxiliary vectors together cost at most 2b per target dimension.
variable {s t n : ℕ} {W : System s t} {b x loss unit : ℝ}
  {d : Divisibility.Data W unit} {y : Fin n → Vec t}

theorem exact_long (a : Bounds d b x loss) (hb : 0 < b) (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b)
    {δ c : ℝ} (independent : LinearIndependent ℂ y)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (index : W.places.Index y δ) (small : W.Covolume y c) :
    t * (W.main - loss - 2 * b) ≤ c + 2 * δ := by
  obtain ⟨m, z, hz, full, dimension⟩ := exists_extend_basis_of_span_eq_top independent a.span
  have card : t = n + m := by simpa [Vec] using dimension
  have arch := complete W a.fixed small (fun i => a.short _ (hz i))
  have h := a.norms.lower (nonzero W a.positive a.injective full) arch (a.height hz card index)
  linarith only [h, completion_cost hb room many card]

-- The rounded translate count leaves two units of slack in budget20.
theorem budget18 {L e : ℝ} (hl : 45 ≤ L) (he : 0 ≤ e) (hb : exp L ≤ e) :
    2 * (L * e) + 2 * exp L + 8 * (2 * L - 1 / 2) * e ≤
      (1 - 4 / exp L ^ 2) * (18 * (L * e)) := by
  have pos : 0 < L := by linarith
  refine Transported.deduct ℝ (· ≤ ·) (· + ·) (· * ·) 0 1 (fun _ _ _ => le_trans)
    (fun _ _ _ h => add_le_add_right h _) (fun _ _ _ h => le_of_add_le_add_right h)
    (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a => (one_mul a).le)
    (fun a b c => (mul_add a b c).le) _ _
    (4 * (L * e) + 8 * (2 * L - 1 / 2) * e + 2 * e) _ (2 * (L * e))
    (sub_le_self _ (by positivity)) (by positivity) ?_ ?_
  · linarith only [hb]
  · rw [show 18 * (L * e) + 2 * (L * e) = 20 * (L * e) by ring]
    exact Spread.budget20 hl he

-- At unit cost e=exp L, 17 is too small for this particular envelope.
theorem budget17Fails {L : ℝ} (hl : 45 ≤ L) :
    (1 - 4 / exp L ^ 2) * (17 * (L * exp L)) <
      2 * (L * exp L) + 2 * exp L + 8 * (2 * L - 1 / 2) * exp L := by
  have pos : 0 < L := by linarith
  apply lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (sub_le_self _ (by positivity)))
  nlinarith [exp_pos L, mul_le_mul_of_nonneg_right hl (exp_pos L).le]

end Inequality.Covolume
end
