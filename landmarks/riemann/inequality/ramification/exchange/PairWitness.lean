import PairTests
import ExchangeBound

noncomputable section
namespace Inequality.Adic.Metrics.Tower.Auxiliary
open Divisibility Divisibility.Minors Module

variable {s t : ℕ} {u : Tower t} (a : u.Auxiliary) (v : Place)
    (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (r : Rates) (full : ℕ) (raw : W.G → (Vec s →ₗ[ℂ] Vec t))

def pairPivot : Prop :=
  CheckedPivot v ((prime v : integers v) ^ ⌊allowance v r full⌋₊) (threshold v r)
    (evaluations L W raw (a.pairRows v))

theorem pivot_iff [Finite W.G] :
    a.pairPivot v L W r full raw ↔ a.pairBound v L W r full raw := by
  exact exchange_iff (Real.rpow_pos_of_pos
    (by exact_mod_cast v.below.property.pos : 0 < (prime v : ℝ)) _)

omit [Module.Finite ℤ L] [Module.Free ℤ L] in
theorem comparisons [Fintype W.G] :
    Fintype.card (Fin (finrank ℤ L) × (Fin (finrank ℤ L) ⊕ (W.G × ↥(a.pairRows v)))) ≤
      finrank ℤ L * (finrank ℤ L + Fintype.card W.G *
        (u.k (a.choose v) + u.k (a.choose (conjugate v)))) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.count v)) _)

end Inequality.Adic.Metrics.Tower.Auxiliary
end
