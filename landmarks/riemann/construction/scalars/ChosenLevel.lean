import Separate

noncomputable section
namespace Quadratic.Level.Finite
open New NumberField IsDedekindDomain HeightOneSpectrum
attribute [local instance] residueClass

/-- Support at N and integrality suffice for the auxiliary congruence. -/
theorem off_support {K : Type} [Field K] [NumberField K] {t s : 𝓞 K}
    (hs : s.val ≠ 0) (sep : IsCoprime t s) (x : Adeles K)
    (hx : x ∈ integers K)
    (outside : ∀ v : HeightOneSpectrum (𝓞 K), t ∉ v.asIdeal → x v = 1) :
    x - 1 ∈ scaled K s.val := by
  rw [scaled_iff K hs]
  intro v
  change diagonal K s.val⁻¹ v * (x v - 1) ∈ v.adicCompletionIntegers K
  by_cases h : t ∈ v.asIdeal
  · have notMem : s ∉ v.asIdeal := Ideal.IsPrime.notMem_of_isCoprime_of_mem sep h
    have hv : v.valuation K s.val = 1 := (valuation_eq_one_iff_notMem (K := K) v).mpr notMem
    have inv : diagonal K s.val⁻¹ v ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers]
      rw [show Valued.v (diagonal K s.val⁻¹ v) = v.valuation K s.val⁻¹ from
        valuedAdicCompletion_eq_valuation' v _]
      rw [map_inv₀, hv, inv_one]
    exact (v.adicCompletionIntegers K).mul_mem _ _ inv
      ((v.adicCompletionIntegers K).sub_mem (hx v) (v.adicCompletionIntegers K).one_mem)
  · rw [outside v h, sub_self, mul_zero]
    exact (v.adicCompletionIntegers K).zero_mem

theorem scalar_chosen {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (fields cutoff)) (hl : 45 ≤ @Data.logB P (fields cutoff) D)
    (z : fractions D) : (localScalar D z).val - 1 ∈ J D :=
  off_support (s := scale D) (principal_ne_zero D) (separate D hl) _
    (scalar_integral D z) (scalar_away D z)

end Quadratic.Level.Finite
end
