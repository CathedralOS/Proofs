/- check.py supplies the exact remainder, parameter structure, hypotheses
   and the translated interpolation lemma. -/
namespace Estimate

open Filter Real New

/-- For an even modulus the successor has the nonzero residue q/2.
Doubling that residue gives zero modulo q. -/
theorem evenClass {q d : ℕ} (pos : 0 < q) (even : 2 ∣ q)
    (hd : d ≡ q / 2 - 1 [MOD q]) : q ∣ 2 * (d + 1) ∧ ¬ q ∣ d + 1 := by
  obtain ⟨k, rfl⟩ := even
  have shift : d + 1 ≡ k [MOD 2 * k] := by
    simpa only [show 2 * k / 2 - 1 + 1 = k by omega] using hd.add_right 1
  exact ⟨((shift.mul_left 2).dvd_iff dvd_rfl).mpr dvd_rfl, fun bad =>
    Nat.not_dvd_of_pos_of_lt (by omega) (by omega) ((shift.dvd_iff dvd_rfl).mp bad)⟩

private theorem rounding {y t : ℝ} (hy : 2 ≤ y) (lo : -1 ≤ t) (hi : t ≤ 0) :
    (⌊y⌋₊ : ℝ) ^ t ≤ 2 * y ^ t := by
  have pos := two_pos.trans_le hy
  have half : y / 2 ≤ ⌊y⌋₊ := by linarith [Nat.lt_floor_add_one y]
  calc
    _ ≤ (y / 2) ^ t := rpow_le_rpow_of_nonpos (half_pos pos) half hi
    _ = y ^ t / 2 ^ t := div_rpow pos.le zero_le_two t
    _ ≤ y ^ t / 2 ^ (-1 : ℝ) := div_le_div_of_nonneg_left
        (rpow_nonneg pos.le _) (rpow_pos_of_pos two_pos _) (rpow_le_rpow_of_exponent_le one_le_two lo)
    _ = _ := by rw [rpow_neg_one, div_inv_eq_mul, mul_comm]

theorem oneSided (integer : IntegerEstimate) (difference : FloorDifference) : OneSided := by
  intro q _ multiple d prime hd ε he
  let P : Parameters := ⟨q, d, multiple, prime.out, evenClass (NeZero.pos q) (by omega) hd⟩
  obtain ⟨δ, positive, small⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 100) (div_pos he (by norm_num : (0 : ℝ) < 7)))
  obtain ⟨cap, budget⟩ := lt_min_iff.mp small
  let C : ℝ := 64 * q.totient + 3
  let t := -1 / 2 + 6 * δ
  have lo : -1 ≤ t := by unfold t; linarith
  have hi : t ≤ 0 := by unfold t; linarith
  have hf : ∀ᶠ y : ℝ in atTop, primeRemainder d q ⌊y⌋₊ ≤ C * (⌊y⌋₊ : ℝ) ^ t :=
    tendsto_nat_floor_atTop.eventually (integer P positive cap)
  filter_upwards [hf, (tendsto_rpow_atTop positive).eventually_ge_atTop (2 * C + 26),
    eventually_ge_atTop 2] with y bound large hy
  have one : 1 ≤ y := one_le_two.trans hy
  have pos := one_pos.trans_le one
  refine Transported.interpolate ℝ (· ≤ ·) (· + ·) (· * ·)
    (fun _ _ _ => le_trans) (fun _ _ _ _ => add_le_add)
    (primeRemainder d q y) (primeRemainder d q ⌊y⌋₊) (26 / y) C 26 2
    ((⌊y⌋₊ : ℝ) ^ t) (y ^ t) (y ^ δ) (y ^ (-1 / 2 + ε))
    (fun _ _ h => mul_le_mul_of_nonneg_left h (by unfold C; positivity))
    (fun _ _ h => mul_le_mul_of_nonneg_right h (rpow_nonneg pos.le _))
    (sub_le_iff_le_add'.mp (difference hy)) bound (rounding hy lo hi) ?_ ?_ large ?_
  · rw [div_eq_mul_inv, ← rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le one lo) (by norm_num)
  · exact le_of_eq (by ring)
  · rw [← rpow_add pos]
    exact rpow_le_rpow_of_exponent_le one (by unfold t; linarith)

end Estimate

example : New.IntegerEstimate → New.FloorDifference → New.OneSided := Estimate.oneSided
#print axioms Transported.interpolate
#print axioms Estimate.oneSided
