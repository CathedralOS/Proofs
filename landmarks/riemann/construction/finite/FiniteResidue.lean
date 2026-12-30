import FiniteTests

namespace Quadratic.Level.Finite
open New NumberField IsDedekindDomain HeightOneSpectrum WithZero Ideal
attribute [local instance] residueClass
variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

theorem auxiliary_valuation (v : Place (E D)) (i : Fin 2)
    (h : (auxiliary D i : 𝓞 (E D)) ∈ v.asIdeal) :
    v.intValuation (auxiliary D i) = exp (-1 : ℤ) := by
  let s := @Data.towerExp P (fields cutoff) D
  let p := auxiliary D i
  have hp : p.Prime := @Data.levelPrime_prime P (fields cutoff) D i
  have : Fact p.Prime := ⟨hp⟩
  have h₁ : p ≡ 1 [MOD P.q₁ s * P.d] :=
    (@Data.levelPrime_modEq_one_q₂_sq P (fields cutoff) D i).of_dvd
      (Parameters.q₁_mul_d_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))
  have unram := (Level.split (embedding P.d (P.q₁ s)) h₁ v.asIdeal h).1
  have : v.asIdeal.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff v.isPrime.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using h)
  have map : (span {(p : ℤ)}).map (algebraMap ℤ (𝓞 (E D))) = span {(p : 𝓞 (E D))} := by
    rw [map_span, Set.image_singleton]
    simp
  have nz : (p : 𝓞 (E D)) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (span {(p : ℤ)}) v.asIdeal
    (by rw [map]; exact span_singleton_eq_bot.ne.mpr nz), map] at unram
  rw [v.intValuation_eq_exp_neg_multiplicity nz, unram, Nat.cast_one]

theorem scale_bound (v : Place (E D)) :
    exp (-1 : ℤ) ≤ v.intValuation (scale D) := by
  have hp (i : Fin 2) : (auxiliary D i).Prime := @Data.levelPrime_prime P (fields cutoff) D i
  have cop : (auxiliary D 0).Coprime (auxiliary D 1) :=
    (Nat.coprime_primes (hp 0) (hp 1)).mpr (fun h =>
      (by decide : (0 : Fin 2) ≠ 1) (@Data.levelPrime_injective P (fields cutoff) D 0 1 h))
  let a : Integers P := @Data.piMBar P (fields cutoff) D
  let φ := RingOfIntegers.mapRingHom (algebraMap (QuadField P.d) (E D))
  have eq : scale D * φ a = (auxiliary D 0 : 𝓞 (E D)) * auxiliary D 1 := by
    change φ (star a) * φ a = _
    rw [mul_comm (φ (star a)), ← map_mul, show a * star a = (auxiliary D 0 : Integers P) * auxiliary D 1 from
      @Data.piMBar_mul_star P (fields cutoff) D, map_mul, map_natCast, map_natCast]
  refine le_trans ?_ (mul_le_of_le_one_right (show 0 ≤ v.intValuation (scale D) from zero_le)
    (v.intValuation_le_one (φ a)))
  rw [← map_mul, eq, map_mul]
  by_cases h : (auxiliary D 0 : 𝓞 (E D)) ∈ v.asIdeal
  · have other := v.isPrime.notMem_of_isCoprime_of_mem cop.cast h
    rw [auxiliary_valuation D v 0 h, intValuation_eq_one_iff.mpr other, mul_one]
  · rw [intValuation_eq_one_iff.mpr h, one_mul]
    by_cases k : (auxiliary D 1 : 𝓞 (E D)) ∈ v.asIdeal
    · exact (auxiliary_valuation D v 1 k).symm.le
    · rw [intValuation_eq_one_iff.mpr k]
      exact (exp_lt_one_iff.mpr (by decide : (-1 : ℤ) < 0)).le

-- At the finitely many supporting places first-order reduction suffices.
theorem residue_iff (x : integers (E D)) :
    x.val ∈ J D ↔ ∀ v : Place (E D), scale D ∈ v.asIdeal →
      IsLocalRing.residue _ (evaluate (E D) v x) = 0 := by
  have val (v : Place (E D)) : v.valuation (E D) (principal D) = v.intValuation (scale D) :=
    valuation_of_algebraMap (K := E D) v (scale D)
  have test (v : Place (E D)) :
      IsLocalRing.residue _ (evaluate (E D) v x) = 0 ↔ Valued.v (x.val v) < 1 := by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      adicCompletionIntegers.isUnit_iff_valued_eq_one]
    exact (lt_iff_le_and_ne.trans (and_iff_right
      ((mem_adicCompletionIntegers _ _ v).mp (x.property v)))).symm
  rw [valuation_iff]
  constructor
  · intro h v hv
    exact (test v).mpr (((h v).trans_eq (val v)).trans_lt ((v.intValuation_lt_one_iff_mem _).mpr hv))
  · intro h v
    rw [val]
    by_cases hv : scale D ∈ v.asIdeal
    · refine le_trans ?_ (scale_bound D v)
      rw [← WithZero.lt_mul_exp_iff_le (by simp), ← WithZero.exp_add]
      simpa using (test v).mp (h v hv)
    · rw [intValuation_eq_one_iff.mpr hv]
      exact (mem_adicCompletionIntegers _ _ v).mp (x.property v)

open Lean in
run_cmd do
  for name in [``scale_eq_star, ``auxiliary_valuation, ``scale_bound, ``residue_iff] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"

end Quadratic.Level.Finite
