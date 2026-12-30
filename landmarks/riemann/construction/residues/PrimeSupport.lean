import SplitPrime

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

-- If a principal ideal (π) divides an unramified rational prime,
-- the prime factors of (π) occur only once.
variable {K : Type} [Field K] [NumberField K] {p : ℕ} {π τ : 𝓞 K}

theorem squarefree (prime : p.Prime) (eq : π * τ = p)
    (splitAt : ∀ I : Ideal (𝓞 K), I.IsPrime → (p : 𝓞 K) ∈ I → I.ramificationIdx ℤ = 1) :
    (normalizedFactors (span {π})).Nodup := by
  have hp : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr prime.ne_zero
  have hπ : span {π} ≠ ⊥ := span_singleton_eq_bot.ne.mpr (left_ne_zero_of_mul (show π * τ ≠ 0 by rwa [eq]))
  have hτ : span {τ} ≠ ⊥ := span_singleton_eq_bot.ne.mpr (right_ne_zero_of_mul (show π * τ ≠ 0 by rwa [eq]))
  rw [Multiset.nodup_iff_count_le_one]
  intro I
  by_cases hI : I ∈ normalizedFactors (span {π})
  · obtain ⟨hprime, hsub⟩ := (Ideal.mem_normalizedFactors_iff hπ).mp hI
    have hmem : (p : 𝓞 K) ∈ I := eq ▸ I.mul_mem_right τ (hsub (Ideal.subset_span (Set.mem_singleton π)))
    have : I.LiesOver (span {(p : ℤ)}) :=
      (liesOver_span_iff hprime.ne_top (Nat.prime_iff_prime_int.mp prime)).mpr (by simpa using hmem)
    have map : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 K)) = span {π} * span {τ} := by
      rw [map_span, Set.image_singleton, span_singleton_mul_span_singleton, eq]
      simp
    have index := splitAt I hprime hmem
    rw [Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count (span {(p : ℤ)}) I
      (by rw [map]; exact mul_ne_zero hπ hτ), map, normalizedFactors_mul hπ hτ,
      Multiset.count_add] at index
    exact (Nat.le_add_right ..).trans_eq index
  · rw [Multiset.count_eq_zero.mpr hI]
    exact Nat.zero_le _

def support (π : 𝓞 K) : Finset (Ideal (𝓞 K)) := (normalizedFactors (span {π})).toFinset

theorem support_iff (hne : π ≠ 0) (I : Ideal (𝓞 K)) :
    I ∈ support π ↔ I.IsPrime ∧ π ∈ I := by
  rw [support, Multiset.mem_toFinset, Ideal.mem_normalizedFactors_iff
    (span_singleton_eq_bot.ne.mpr hne), span_singleton_le_iff_mem]

theorem norm_support (prime : p.Prime) (eq : π * τ = p)
    (splitAt : ∀ I : Ideal (𝓞 K), I.IsPrime → (p : 𝓞 K) ∈ I →
      I.ramificationIdx ℤ = 1 ∧ absNorm I = p) :
    absNorm (span {π}) = p ^ (support π).card := by
  have hπ : π ≠ 0 := left_ne_zero_of_mul (show π * τ ≠ 0 by rw [eq]; exact Nat.cast_ne_zero.mpr prime.ne_zero)
  have nodup := squarefree prime eq (fun I h m => (splitAt I h m).1)
  have product : ∏ I ∈ support π, I = span {π} := by
    rw [Finset.prod_eq_multiset_prod, support, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr nodup,
      Multiset.map_id', prod_normalizedFactors_eq_self (span_singleton_eq_bot.ne.mpr hπ)]
  rw [← product, map_prod, ← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro I hi
  obtain ⟨hI, mem⟩ := (support_iff hπ I).mp hi
  exact (splitAt I hI (eq ▸ I.mul_mem_right τ mem)).2

end Quadratic.Level
end
