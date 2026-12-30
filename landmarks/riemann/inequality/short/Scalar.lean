import Covolume

noncomputable section
namespace Inequality
open Real Finset Matrix

namespace Divisibility.Rates
variable (r : Rates)

def totalGain : ℝ := ∑ l ∈ r.support, r.gain l * log l

-- All automorphisms fix the rational scalar, including when a floor
-- exponent is negative. Pay at most one log per prime for rounding.
theorem scalar_le {e b : ℝ} (σ : ℂ ≃+* ℂ)
    (mass : ∑ l ∈ r.support, r.error l * log l ≤ e)
    (size : ∑ l ∈ r.support, log l ≤ b) :
    ‖σ r.scalar‖ ≤ exp (-r.totalGain + e + b) := by
  have nz (l : ℕ) (hl : l ∈ r.support) : (l : ℝ) ≠ 0 :=
    by exact_mod_cast (r.primes l hl).ne_zero
  have ne (l : ℕ) (hl : l ∈ r.support) : (l : ℝ) ^ (-r.exponent l) ≠ 0 :=
    zpow_ne_zero _ (nz l hl)
  simp only [scalar, map_prod, map_zpow₀, map_natCast, norm_prod, norm_zpow, Complex.norm_natCast]
  have pos : 0 < ∏ l ∈ r.support, (l : ℝ) ^ (-r.exponent l) :=
    prod_pos fun l hl => zpow_pos (lt_of_le_of_ne (Nat.cast_nonneg _) (nz l hl).symm) _
  rw [← log_le_iff_le_exp pos, log_prod ne]
  refine le_trans ?_ (add_le_add (add_le_add le_rfl mass) size)
  simp only [totalGain, ← sum_neg_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro l _
  rw [log_zpow, Int.cast_neg, exponent]
  linarith only [mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (r.gain l - r.error l)).le
    (log_natCast_nonneg l)]

end Divisibility.Rates

theorem System.size_smul {s t : ℕ} (W : System s t) (c : ℂ) (v : Vec t) (σ : ℂ ≃+* ℂ) :
    W.size (c • v) σ = ‖σ c‖ ^ 2 * W.size v σ := by
  have eq : W.coord σ (c • v) = σ c • W.coord σ v := by
    ext i
    simp [System.coord]
  simp only [System.size, eq, star_smul, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.re_ofReal_mul]

end Inequality
end
