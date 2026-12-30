import RankCount

noncomputable section
namespace Inequality.Ramification.Spanning
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix Minimum
open Module Submodule
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- A lower bound at full degree wins against every proper subspace.
    No asymptotic notation or limiting operations are needed. -/
theorem beats_proper {d k : ℕ} (hd : 0 < d) (hk : 0 < k) (a : ℕ) :
    ∃ n : ℕ, 0 < n ∧ (a * n) ^ (d * (k - 1)) < n ^ (d * k) := by
  let e := d * (k - 1)
  let n := a ^ e + 1
  have pos : 0 < n := Nat.succ_pos _
  refine ⟨n, pos, ?_⟩
  have deg : e + 1 ≤ d * k := by
    have eq : e + d = d * k := by
      unfold e
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ k from hk)]
    exact eq ▸ Nat.add_le_add_left hd e
  rw [mul_pow, mul_comm (a ^ _)]
  exact (Nat.mul_lt_mul_of_pos_left (show a ^ e < n from Nat.lt_succ_self _) (pow_pos pos e)).trans_le
    (by rw [← pow_succ]; exact Nat.pow_le_pow_right pos deg)

def FullGrowth (c : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ X : Ambient D,
    n ^ (finrank ℚ (E D) * width D) ≤ Nat.card (box D X (c * n))

theorem of_growth (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    {c : ℝ} (growth : FullGrowth D c) : ∃ B, ShortBases D B := by
  obtain ⟨a, ha⟩ := exists_nat_gt ((width D : ℝ) * (2 * c) ^ 2)
  have hpos : (0 : ℝ) < a := lt_of_le_of_lt (by positivity) ha
  have positive : 0 < a := by exact_mod_cast hpos
  have hd : 0 < finrank ℚ (E D) := Module.finrank_pos
  obtain ⟨n, hn, wins⟩ := beats_proper hd (width_pos D hl) a
  refine ⟨c * n, short_of_many D (Nat.mul_pos positive hn).ne' ?_
    (fun X => wins.trans_le (growth n hn X))⟩
  rw [Nat.cast_mul, ← mul_assoc, mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hn.ne'),
    div_pow, ← mul_div_assoc, div_lt_one (by positivity)]
  exact ha.trans_le (le_self_pow₀ (by exact_mod_cast (show 1 ≤ a from positive)) (by decide))

end Inequality.Ramification.Spanning
end
