import Price
import Sharp

noncomputable section
namespace Inequality.Threshold
open New Real

-- A stronger moment estimate may be spent at a lower precision.
def relax {s t : ℕ} {W : System s t} [Group W.G] [Fintype W.G] {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {H L : ℝ} (h : H ≤ L) (w : Spread.Witness W (exp L) S T) :
    Spread.Witness W (exp H) S T where
  positive := w.positive
  ρ := w.ρ
  unitary := w.unitary
  pr := w.pr
  symmetric := w.symmetric
  commutes := w.commutes
  B := w.B
  near := w.near.mono (by gcongr)
  moment := w.moment.trans (by gcongr)
  cut := w.cut
  injective := w.injective
  codim := w.codim.trans (by gcongr)
  basis := w.basis
  ranges := w.ranges

theorem completion {n m t : ℕ} {P : Parameters} {fields : Construction.Fields}
    (D : @Data P fields) (hl : 45 ≤ D.logB)
    (many : (1 - 4 / exp (precision D) ^ 2) * t ≤ (n : ℝ)) (card : t = n + m) :
    (m : ℝ) * (2 * D.x₁ ^ 2 * D.b ^ 2 + D.b) ≤ t * D.b := by
  have dim : (t : ℝ) = n + m := by exact_mod_cast card
  have few : (m : ℝ) ≤ t * (4 / exp (precision D) ^ 2) := by linarith only [dim, many]
  have hb : 0 < D.b := exp_pos _
  refine (mul_le_mul_of_nonneg_right few (by positivity)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (room D hl) (by positivity)

-- The missing fraction of the target costs at most one more unit.
theorem budget {H L e : ℝ} (h : 48 ≤ H) (half : L ≤ 2 * H)
    (he : 0 ≤ e) (hb : 2 * exp L ≤ e) :
    5 * e + L * e + 2 * exp L + 4 * (2 * H - 1 / 2) * e ≤
      (1 - 4 / exp H ^ 2) * ((L + 8 * H + 5) * e) := by
  have paid : 4 * (L + 8 * H + 5) ≤ exp H ^ 2 := by
    nlinarith [add_one_le_exp H]
  have reserve : L + 8 * H + 4 ≤ (1 - 4 / exp H ^ 2) * (L + 8 * H + 5) := by
    field_simp
    linarith only [paid]
  linarith only [mul_le_mul_of_nonneg_right reserve he, hb]

end Inequality.Threshold
end
