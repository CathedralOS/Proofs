
namespace Remainder

open ArithmeticFunction Finset New Real

theorem clippedShift {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    max (x - a) 0 - max (x - b) 0 ≤ b - a := by
  apply sub_le_iff_le_add'.mpr
  exact Transported.clipped_shift ℝ (· ≤ ·) (· + ·) (· - ·) (fun t => max t 0) 0 x a b h
    (fun _ _ _ => le_trans) (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)
    (fun _ _ => max_le) (fun _ _ _ h => add_le_add_left h _) (fun _ _ => add_nonneg)
    (fun _ _ => sub_nonneg.mpr) (by intros; linarith)

variable {d : ℕ} [Fact d.Prime] {q : ℕ}

private theorem weight (i : ℕ) : 0 ≤ lambdaKResidueClass d q i ∧
    lambdaKResidueClass d q i ≤ 2 * Λ i := by
  have hv : 0 ≤ 1 - (chiK d i : ℝ) ∧ 1 - (chiK d i : ℝ) ≤ 2 := by
    simp only [chiK, quadraticChar_apply, quadraticCharFun]
    split_ifs <;> norm_num
  unfold lambdaKResidueClass vonMangoldt.residueClass
  rw [Set.indicator]
  split
  · rw [mul_comm]
    exact ⟨mul_nonneg hv.1 vonMangoldt_nonneg,
      mul_le_mul_of_nonneg_right hv.2 vonMangoldt_nonneg⟩
  · rw [zero_mul]
    exact ⟨le_rfl, mul_nonneg zero_le_two vonMangoldt_nonneg⟩

-- Pad the shorter sum by zeros, so both remainders use exactly the same indices.
private theorem moments {t : ℝ} {n : ℕ} (ht : 0 < t) (hn : ⌊t⌋₊ ≤ n) :
    lambdaKSum d q 0 t - lambdaKSum d q 1 t =
      ∑ i ∈ Icc 1 n, lambdaKResidueClass d q i * max (1 / (i : ℝ) - 1 / t) 0 := by
  simp only [lambdaKSum, pow_zero, pow_one, mul_one, div_one, sum_div, ← sum_sub_distrib]
  calc
    _ = ∑ i ∈ Icc 1 ⌊t⌋₊, lambdaKResidueClass d q i * max (1 / (i : ℝ) - 1 / t) 0 := by
      apply sum_congr rfl
      intro i hi
      obtain ⟨hl, hu⟩ := mem_Icc.mp hi
      have hp : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i from hl)
      have hb := (Nat.le_floor_iff ht.le).mp hu
      rw [max_eq_left (sub_nonneg.mpr (one_div_le_one_div_of_le hp hb)),
        div_mul_cancel₀ _ hp.ne']
      ring
    _ = _ := by
      apply sum_subset (Icc_subset_Icc_right hn)
      intro i hi missed
      have hi' : t < i := (Nat.floor_lt ht.le).mp (by
        simp only [mem_Icc] at *
        omega)
      rw [max_eq_right (sub_nonpos.mpr (one_div_le_one_div_of_le ht hi'.le)), mul_zero]

private theorem increment {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    let δ := (lambdaKSum d q 0 z - lambdaKSum d q 1 z) -
      (lambdaKSum d q 0 y - lambdaKSum d q 1 y)
    0 ≤ δ ∧ δ ≤ 6 * ((z - y) / y) := by
  have hz := hy.trans_le hyz
  have h := one_div_le_one_div_of_le hy hyz
  dsimp only
  rw [moments hz le_rfl, moments hy (Nat.floor_mono hyz), ← sum_sub_distrib]
  constructor
  · apply sum_nonneg
    intro i _
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_left (max_le_max_right 0 (sub_le_sub_left h _)) (weight i).1
  calc
    _ ≤ ∑ i ∈ Icc 1 ⌊z⌋₊, (2 * Λ i) * (1 / y - 1 / z) := by
      apply sum_le_sum
      intro i _
      rw [← mul_sub]
      obtain ⟨lo, hi⟩ := weight (d := d) (q := q) i
      exact (mul_le_mul_of_nonneg_left (clippedShift h _) lo).trans
        (mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr h))
    _ ≤ 2 * (3 * z) * (1 / y - 1 / z) := by
      rw [← sum_mul, ← mul_sum]
      have hb := (Estimate.mangoldtSum ⌊z⌋₊).trans
        (mul_le_mul_of_nonneg_left (Nat.floor_le hz.le) (by norm_num))
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb zero_le_two)
        (sub_nonneg.mpr h)
    _ = _ := by field_simp; ring

variable [NeZero q]

theorem relativeSix {y z : ℝ} (hy : 1 ≤ y) (hyz : y ≤ z) :
    |primeRemainder d q z - primeRemainder d q y| ≤ 6 * ((z - y) / y) := by
  have hp := one_pos.trans_le hy
  have hz := hp.trans_le hyz
  have ht : (1 : ℝ) ≤ q.totient := by
    exact_mod_cast (show 1 ≤ q.totient from Nat.totient_pos.mpr (NeZero.pos q))
  have hlog := sub_nonneg.mpr (log_le_log hp hyz)
  have hcost : (log z - log y) / q.totient ≤ (z - y) / y := by
    apply (div_le_self hlog ht).trans
    rw [← log_div hz.ne' hp.ne', sub_div, div_self hp.ne']
    exact log_le_sub_one_of_pos (div_pos hz hp)
  obtain ⟨lo, hi⟩ := increment (d := d) (q := q) hp hyz
  have cost := div_nonneg hlog (Nat.cast_nonneg (α := ℝ) q.totient)
  rw [sub_div] at hcost cost
  unfold primeRemainder
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem localTwelve {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvu : v ≤ u + 1) :
    |primeRemainder d q (exp v) - primeRemainder d q (exp u)| ≤ 12 * (v - u) := by
  have h := abs_exp_sub_one_le (x := v - u) (by rw [abs_of_nonneg (sub_nonneg.mpr huv)]; linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr huv)] at h
  have hb := (le_abs_self _).trans h
  rw [exp_sub] at hb
  have h6 := relativeSix (d := d) (q := q) (one_le_exp hu) (exp_le_exp.mpr huv)
  rw [sub_div, div_self (exp_pos u).ne'] at h6
  linarith

theorem relative : Relative := by
  intro d _ q _ y z hy hyz
  exact (relativeSix (d := d) (q := q) hy hyz).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg (sub_nonneg.mpr hyz) (zero_le_one.trans hy)))

theorem localBound : Local := by
  intro d _ q _ u v hu huv hvu
  exact (localTwelve (d := d) (q := q) hu huv hvu).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr huv))

end Remainder

example : Remainder.Relative := Remainder.relative
example : Remainder.Local := Remainder.localBound
#print axioms Transported.clipped_shift
#print axioms Remainder.relative
#print axioms Remainder.localBound
