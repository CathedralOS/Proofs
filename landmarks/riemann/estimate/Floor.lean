
namespace Estimate

open ArithmeticFunction Finset New

-- Count each divisor d once for every multiple up to n.
private theorem weighted {n b : ℕ} (h : n ≤ b) :
    ∑ i ∈ Icc 1 b, ((n / i : ℕ) : ℝ) * Λ i = Real.log n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hd : {i ∈ Icc 1 b | i ∣ n + 1} = (n + 1).divisors := by
      ext i
      constructor
      · exact fun hi => Nat.mem_divisors.mpr ⟨(mem_filter.mp hi).2, by omega⟩
      · exact fun hi => mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,
          (Nat.divisor_le hi).trans h⟩, (Nat.mem_divisors.mp hi).1⟩
    simp only [Nat.succ_div, Nat.cast_add, add_mul, apply_ite Nat.cast,
      Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
    rw [sum_add_distrib, ← sum_filter, hd, vonMangoldt_sum, ih (by omega),
      Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_comm]

-- For n = m + k with m ≤ k, log (n choose m) pays for the terms k < i ≤ n.
private theorem step {m k n : ℕ} (hm : m ≤ k) (hs : m + k = n) :
    ∑ i ∈ Icc 1 n, Λ i ≤ (∑ i ∈ Icc 1 k, Λ i) + n := by
  have h : ∑ i ∈ Icc 1 n, (Λ i + ((m / i : ℕ) : ℝ) * Λ i + ((k / i : ℕ) : ℝ) * Λ i) ≤
      ∑ i ∈ Icc 1 n, ((if i ≤ k then Λ i else 0) + ((n / i : ℕ) : ℝ) * Λ i) := by
    apply sum_le_sum
    intro i hi
    have ⟨hl, hu⟩ := mem_Icc.mp hi
    split
    · rw [add_assoc, ← add_mul]
      apply add_le_add_right
      apply mul_le_mul_of_nonneg_right _ vonMangoldt_nonneg
      exact_mod_cast hs ▸ (Nat.div_add_div_le_add_div (x := m) (y := k) (z := i))
    · simp only [Nat.div_eq_of_lt (show m < i by omega), Nat.div_eq_of_lt (show k < i by omega),
        Nat.cast_zero, zero_mul, add_zero, zero_add]
      exact le_mul_of_one_le_left vonMangoldt_nonneg (by exact_mod_cast Nat.div_pos hu hl)
  have hk : {i ∈ Icc 1 n | i ≤ k} = Icc 1 k := by
    ext i
    simp only [mem_filter, mem_Icc]
    omega
  simp only [sum_add_distrib, ← sum_filter, hk, weighted (show m ≤ n by omega),
    weighted (show k ≤ n by omega), weighted (le_refl n)] at h
  have hp : 0 < n.choose m := Nat.choose_pos (by omega)
  have hd : Real.log n.factorial =
      Real.log (n.choose m) + Real.log m.factorial + Real.log k.factorial := by
    have hc := Nat.choose_mul_factorial_mul_factorial (show m ≤ n by omega)
    rw [show n - m = k by omega] at hc
    rw [← hc, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
  have hb := Real.log_le_log (by positivity : (0 : ℝ) < n.choose m)
    (show (n.choose m : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow n m)
  rw [Real.log_pow] at hb
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) n)
  linarith

-- Splitting at floor(n / 2) gives ψ(n) ≤ ψ(ceil(n / 2)) + n.
theorem mangoldtSum (n : ℕ) : (∑ i ∈ Icc 1 n, Λ i) ≤ 3 * n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ 1
    · interval_cases n <;> simp
    let m := n / 2
    let k := n - m
    have hb : k < n := by dsimp [k, m]; omega
    have hs : m + k = n := by dsimp [k, m]; omega
    apply (step (m := m) (k := k) (by dsimp [k, m]; omega) hs).trans
    exact (add_le_add_left (ih k hb) (n : ℝ)).trans (by exact_mod_cast
      (show 3 * k + n ≤ 3 * n by dsimp [k, m]; omega))

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

private theorem term (i : ℕ) : lambdaKResidueClass d q i ≤ 2 * Λ i := by
  have hb : (1 - (chiK d i : ℝ)) ≤ 2 := by
    simp only [chiK, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  unfold lambdaKResidueClass vonMangoldt.residueClass
  rw [Set.indicator]
  split
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hb vonMangoldt_nonneg
  · rw [zero_mul]
    exact mul_nonneg zero_le_two vonMangoldt_nonneg

private theorem sumBound (n : ℕ) :
    (∑ i ∈ Icc 1 n, lambdaKResidueClass d q i / i * i) ≤ 6 * n := by
  calc
    _ ≤ ∑ i ∈ Icc 1 n, 2 * Λ i := by
      apply sum_le_sum
      intro i hi
      have hp : 0 < i := (mem_Icc.mp hi).1
      rw [div_mul_cancel₀ _ (by positivity)]
      exact term i
    _ ≤ _ := by rw [← mul_sum]; linarith [mangoldtSum n]

variable [NeZero q]

-- Only the first moment and the logarithm change within a floor interval.
theorem floorSix {y : ℝ} (hy : 1 ≤ y) :
    primeRemainder d q y - primeRemainder d q ⌊y⌋₊ ≤ 6 / y := by
  let n := ⌊y⌋₊
  let w := ∑ i ∈ Icc 1 n, lambdaKResidueClass d q i / i * i
  have hp := one_pos.trans_le hy
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.floor_pos.mpr hy
  have hl : (n : ℝ) ≤ y := Nat.floor_le hp.le
  have hu : y - n ≤ 1 := by linarith [show y < n + (1 : ℝ) from Nat.lt_floor_add_one y]
  have hb : w / n ≤ 6 := (div_le_iff₀ hn).mpr (sumBound n)
  let cost := (Real.log y / q.totient - Real.log n / q.totient) * y
  have hc : 0 ≤ cost := mul_nonneg (sub_nonneg.mpr
    (div_le_div_of_nonneg_right (Real.log_le_log hn hl) (Nat.cast_nonneg _))) hp.le
  have he : (primeRemainder d q y - primeRemainder d q ⌊y⌋₊) * y =
      w / n * (y - n) - cost := by
    simp only [primeRemainder, lambdaKSum, Nat.floor_natCast, pow_zero, pow_one, div_one]
    dsimp [cost, w, n]
    have h : (⌊y⌋₊ : ℝ) ≠ 0 := hn.ne'
    field_simp
    ring
  rw [le_div_iff₀ hp, he]
  exact Transported.floor_loss ℝ (· ≤ ·) (· - ·) (· * ·) 0 1 6 (w / n) (y - n) cost
    (fun _ _ _ => le_trans) (fun _ _ => sub_le_self _)
    (fun _ _ _ => mul_le_mul_of_nonneg_right)
    (fun _ _ _ => mul_le_mul_of_nonneg_left) (fun x => (mul_one x).le)
    hb (by norm_num) (sub_nonneg.mpr hl) hu hc

theorem floorDifference : FloorDifference := by
  intro d _ q _ y hy
  exact (floorSix (d := d) (q := q) (one_le_two.trans hy)).trans
    (div_le_div_of_nonneg_right (by norm_num) (zero_le_two.trans hy))

end Estimate

example : New.FloorDifference := Estimate.floorDifference
#print axioms Transported.floor_loss
#print axioms Estimate.floorDifference
