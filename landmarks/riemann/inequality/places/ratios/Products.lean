import Endpoint

noncomputable section
namespace Inequality.Adic.Ratios
open Finset Real

variable {t : ℕ} {f : Family t} {a : Pairing f} {x : ℝ}

theorem increase {g : Place → ℂ} {y : ℝ} (h : valuations.Height g x) (le : x ≤ y) :
    valuations.Height g y := by
  obtain ⟨H, α, e, nz, arch, finite, total⟩ := h
  exact ⟨H, α, e, nz, arch, finite, fun S hS => (total S hS).trans le⟩

theorem product {ι : Type} (s : Finset ι) (g : ι → Place → ℂ)
    (h : ∀ i ∈ s, valuations.Height (g i) x) :
    valuations.Height (∏ i ∈ s, g i) (s.card * x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty, Nat.cast_zero, zero_mul]
    exact ⟨1, 0, 0, one_ne_zero, by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul, add_comm]
    exact valuations.multiply _ _ _ _ (h i (mem_insert_self ..))
      (ih fun j hj => h j (mem_insert_of_mem hj))

-- Square first to evaluate the half-integer exponent at a nonarchimedean place.
def levelPower (N : ℕ) (e : ℤ) : ℂ := ((N : ℝ) ^ ((e : ℝ) / 2) : ℝ)

theorem levelSquare (N : ℕ) (e : ℤ) : levelPower N e ^ 2 = (N : ℂ) ^ e := by
  rw [levelPower, ← Complex.ofReal_pow, ← Real.rpow_mul_natCast (by positivity),
    Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero, Real.rpow_intCast]
  push_cast
  rfl

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

theorem levelUnit (v : Place) (N : ℕ) (e : ℤ) (h : (prime v).Coprime N) :
    value v (levelPower N e) = 1 := by
  apply (sq_eq_sq₀ (nonneg v _) zero_le_one).mp
  rw [← map_pow, levelSquare, map_zpow₀, natural, (Padic.norm_natCast_eq_one_iff (p := v.below)).mpr h,
    one_zpow, one_pow]

theorem levelFree (a : Pairing f) (e : ℤ) :
    valuations.Height (fun v => (levelPower (f.level (a.choose v)) e)⁻¹) 0 := by
  refine ⟨1, 0, 0, one_ne_zero, by simp, fun v => ?_, by simp⟩
  change value v _ ≤ exp 0
  rw [one_mul, map_inv₀, levelUnit v _ _ (a.allowed v), inv_one, exp_zero]

variable {pairs : Finset (ℕ × ℕ)} {width : ℕ}

structure Chain (a : Pairing f) (pairs : Finset (ℕ × ℕ)) (width : ℕ) (x : ℝ) where
  exponent : ℤ
  depth : ℕ × ℕ → ℕ
  limit : ∀ i ∈ pairs, depth i ≤ width
  factor : ℕ × ℕ → ℕ → f.Twist → ℂ
  small : ∀ i ∈ pairs, ∀ z ∈ Icc 1 (depth i),
    valuations.Height (fun v => (factor i z (a.choose v))⁻¹) x

def Chain.scalar (c : Chain a pairs width x) (ξ : f.Twist) : ℂ :=
  levelPower (f.level ξ) c.exponent * ∏ i ∈ pairs, ∏ z ∈ Icc 1 (c.depth i), c.factor i z ξ

theorem Chain.height (c : Chain a pairs width x) (hx : 0 ≤ x) :
    valuations.Height (fun v => (c.scalar (a.choose v))⁻¹) (pairs.card * (width * x)) := by
  let g := fun i z v => (c.factor i z (a.choose v))⁻¹
  have inner (i) (hi : i ∈ pairs) :
      valuations.Height (∏ z ∈ Icc 1 (c.depth i), g i z) (width * x) := by
    apply increase (product _ (g i) (c.small i hi))
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (c.limit i hi)) hx
  have h := valuations.multiply _ _ _ _ (levelFree a c.exponent) (product _ _ inner)
  rw [zero_add] at h
  convert h using 1
  funext v
  simp [Chain.scalar, g, prod_inv_distrib, mul_comm]

end Inequality.Adic.Ratios
end
