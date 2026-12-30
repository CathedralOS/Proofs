import PrimeSupport

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal
attribute [local instance] residueClass

variable {P : Parameters} {F : Construction.Fields} (D : @Data P F)

theorem aboveLevel (I : Ideal (𝓞 (E D))) (hI : I.IsPrime) (hN : (D.N : 𝓞 (E D)) ∈ I) :
    I.ramificationIdx ℤ = 1 ∧ absNorm I = D.N := by
  have : Fact D.N.Prime := ⟨D.N_prime⟩
  have congruence : D.N ≡ 1 [MOD P.q₁ D.towerExp * P.d] :=
    D.N_modEq_one_q₂_sq.of_dvd
      (Parameters.q₁_mul_d_dvd_q₂.trans (dvd_pow_self _ two_ne_zero))
  exact split (embedding P.d (P.q₁ D.towerExp)) congruence I hN

theorem count (π : 𝓞 (E D)) (eq : π * star π = D.N) : (support π).card = D.f := by
  have norm := norm_support D.N_prime eq (aboveLevel D)
  have conjugate : absNorm (span {star π}) = absNorm (span {π}) := by
    rw [absNorm_span_singleton, absNorm_span_singleton]
    exact congrArg Int.natAbs
      (Algebra.norm_eq_of_algEquiv ((IsCMField.ringOfIntegersComplexConj (E D)).restrictScalars ℤ) π)
  have square : D.N ^ (2 * (support π).card) = D.N ^ (2 * D.f) := by
    rw [two_mul, pow_add, ← norm]
    nth_rw 2 [← conjugate]
    rw [← map_mul, span_singleton_mul_span_singleton, eq, absNorm_span_natCast,
      RingOfIntegers.rank, degree]
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    (Nat.pow_right_injective D.N_prime.two_le square)

end Quadratic.Level
end
