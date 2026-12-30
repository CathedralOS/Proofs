noncomputable section
namespace Inequality.Divisibility
open Real Finset

-- The same scalar is used at every place, including those outside the support.
structure Rates where
  gain : ℕ → ℝ
  error : ℕ → ℝ
  nonnegative : ∀ l, 0 ≤ error l
  support : Finset ℕ
  primes : ∀ l ∈ support, Nat.Prime l
  outside : ∀ l, Nat.Prime l → l ∉ support → gain l - error l = 0

def Rates.exponent (r : Rates) (l : ℕ) : ℤ := ⌊r.gain l - r.error l⌋
def Rates.scalar (r : Rates) : ℂ := ∏ l ∈ r.support, (l : ℂ) ^ (-r.exponent l)

structure Place (t l : ℕ) where
  prime : l.Prime
  O : Subring ℂ
  value : ℂ →*₀ ℝ
  nonneg : ∀ x, 0 ≤ value x
  integers : ∀ x : O, value x ≤ 1
  here : value l = (l : ℝ)⁻¹
  away : ∀ m : ℕ, m.Prime → m ≠ l → value m = 1
  integral : Set (Vec t)

variable {s t l : ℕ}

namespace Place
variable (p : Place t l)

include p in
theorem one_le : 1 ≤ (l : ℝ) := by exact_mod_cast p.prime.one_lt.le

theorem scalar_value (r : Rates) : p.value r.scalar = (l : ℝ) ^ (r.exponent l : ℝ) := by
  rw [Rates.scalar, map_prod, prod_eq_single l, map_zpow₀, p.here, inv_zpow, zpow_neg,
    inv_inv, rpow_intCast]
  · intro m hm hne
    rw [map_zpow₀, p.away m (r.primes _ hm) hne, one_zpow]
  · intro hl
    simp [Rates.exponent, r.outside l p.prime hl]

-- Exact cutoff for a uniform bound at the largest permitted gauge.
include p in
theorem exponent_iff (r : Rates) (z : ℤ) :
    (l : ℝ) ^ (z : ℝ) * (l : ℝ) ^ (r.error l - r.gain l) ≤ 1 ↔ z ≤ r.exponent l := by
  have h : 1 < (l : ℝ) := by exact_mod_cast p.prime.one_lt
  rw [← rpow_add (zero_lt_one.trans h), ← rpow_zero (l : ℝ),
    rpow_le_rpow_left_iff h, Rates.exponent, Int.le_floor]
  constructor <;> intro hz <;> linarith

theorem normalize (r : Rates) {x : ℝ} (h : x ≤ (l : ℝ) ^ (r.error l - r.gain l)) :
    p.value r.scalar * x ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left h (p.nonneg _)).trans ?_
  rw [p.scalar_value]
  exact (p.exponent_iff r _).mpr le_rfl

theorem divisor {j : ℕ} {d : p.O} {a : ℝ} (hj : (j : ℝ) ≤ a) (hd : d ∣ (l : p.O) ^ j) :
    (l : ℝ) ^ (-a) ≤ p.value d := by
  obtain ⟨c, hc⟩ := hd
  refine Transported.divisor_bound ℝ (· ≤ ·) (· * ·) 0 1 (fun _ _ _ => le_trans)
    (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha) (fun x => (mul_one x).le)
    _ _ (p.value c) ?_ (p.nonneg _) (p.integers c)
  change _ ≤ p.value (p.O.subtype d) * p.value (p.O.subtype c)
  rw [← map_mul, ← map_mul, ← hc, map_pow, map_natCast, map_pow, p.here, inv_pow,
      ← rpow_natCast, ← rpow_neg (by positivity : (0 : ℝ) ≤ l)]
  exact rpow_le_rpow_of_exponent_le p.one_le (neg_le_neg hj)

def Carries {I : Type} [Fintype I] [DecidableEq I] (y : I → Vec t) (a : ℝ) : Prop :=
  ∃ u : Matrix I I p.O, (l : ℝ) ^ (-a) ≤ p.value u.det ∧
    ∀ i, (∑ k, (u i k : ℂ) • y k) ∈ p.integral

end Place
end Inequality.Divisibility
end
