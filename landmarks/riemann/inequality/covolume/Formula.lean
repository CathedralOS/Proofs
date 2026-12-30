noncomputable section
namespace Inequality.Covolume
open Real Finset

-- The absolute values range over all embeddings above each prime. This
-- formulation does not require an algebraic closure of a local field.
structure Valuations (V : Type) (prime : V → ℕ) where
  value : V → ℂ →*₀ ℝ
  nonneg : ∀ v x, 0 ≤ value v x
  here : ∀ v, value v (prime v) = (prime v : ℝ)⁻¹
  away : ∀ v p, Nat.Prime p → p ≠ prime v → value v p = 1
  above : ∀ p, Nat.Prime p → ∃ v, prime v = p
  stable : ∀ v (σ : ℂ ≃+* ℂ), ∃ w, prime w = prime v ∧ ∀ x, value v (σ x) = value w x

variable {V : Type} {prime : V → ℕ}
namespace Valuations
variable (L : Valuations V prime)

def support (N : ℕ) := (range N).filter Nat.Prime

theorem natural (v : V) (m N : ℕ) (hm : m ≠ 0) (less : m < N)
    (p : ℕ) (hp : p ∈ support N) (hv : prime v = p) :
    L.value v m = ((p : ℝ)⁻¹) ^ multiplicity p m := by
  have eq : (m : ℂ) = ∏ l ∈ support N, (l : ℂ) ^ multiplicity l m := by
    exact_mod_cast (Nat.prod_pow_prime_multiplicity m hm N less).symm
  rw [eq, map_prod, prod_eq_single_of_mem p hp]
  · rw [map_pow, ← hv, L.here]
  · intro l hl hne
    rw [map_pow, L.away v l (mem_filter.mp hl).2 (hv.symm ▸ hne), one_pow]

theorem log_natural (m N : ℕ) (hm : m ≠ 0) (less : m < N) :
    log m = ∑ p ∈ support N, (multiplicity p m : ℝ) * log p := by
  conv_lhs => rw [← Nat.prod_pow_prime_multiplicity m hm N less]
  simp +contextual [support, log_prod, Nat.Prime.ne_zero]

theorem rational {q : ℚ} (hq : q ≠ 0) {α : ℝ} {e : ℕ → ℝ}
    (infinite : ‖(q : ℂ)‖ ≤ exp α)
    (finite : ∀ v, L.value v q ≤ exp (e (prime v))) :
    ∃ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) ∧ 0 ≤ α + ∑ p ∈ S, e p := by
  let N := q.num.natAbs + q.den + 1
  have hn : q.num.natAbs ≠ 0 := by simpa using hq
  have hd := q.den_nz
  have bound (p : ℕ) (hp : p ∈ support N) :
      ((multiplicity p q.den : ℝ) - multiplicity p q.num.natAbs) * log p ≤ e p := by
    obtain ⟨v,hv⟩ := L.above p (mem_filter.mp hp).2
    have le := finite v
    rw [hv] at le
    have abs : L.value v (q.num : ℂ) = L.value v (q.num.natAbs : ℂ) := by
      have eq : (q.num : ℂ) ^ 2 = (q.num.natAbs : ℂ) ^ 2 := by
        have h := congrArg (fun z : ℤ => (z : ℂ)) (Int.natAbs_sq q.num).symm
        simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using h
      exact (sq_eq_sq₀ (L.nonneg v _) (L.nonneg v _)).mp (by rw [← map_pow, ← map_pow, eq])
    have pos := (L.nonneg v (q : ℂ)).lt_of_ne (Ne.symm ((map_ne_zero (L.value v)).mpr (by simpa using hq)))
    apply (log_le_iff_le_exp pos).mpr at le
    rw [Rat.cast_def, map_div₀, abs, L.natural v _ N hn (by omega) _ hp hv,
        L.natural v _ N hd (by omega) _ hp hv] at le
    have pp : 0 < (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
    rw [log_div (by positivity) (by positivity), log_pow, log_pow, log_inv] at le
    linarith
  refine ⟨support N, fun p hp => (mem_filter.mp hp).2, ?_⟩
  have arch := (log_le_iff_le_exp (norm_pos_iff.2 (Rat.cast_ne_zero.2 hq : (q : ℂ) ≠ 0))).mpr infinite
  rw [Rat.cast_def, norm_div, Complex.norm_intCast, Complex.norm_natCast] at arch
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
  rw [habs] at arch
  rw [log_div (by positivity) (by positivity), log_natural _ N hn (by omega),
      log_natural _ N hd (by omega)] at arch
  have fin := sum_le_sum bound
  simp only [sub_mul, sum_sub_distrib] at fin
  linarith

end Valuations
end Inequality.Covolume
end
