import Field
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.NumberTheory.NumberField.Discriminant.Different

noncomputable section
open NumberField Polynomial Module Algebra
namespace Quadratic

/-- A polynomial vanishing at the integral generator can replace the minimal polynomial
when all we need is membership in the different. -/
private lemma derivative_mem (K L : Type*) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A K]
    [IsFractionRing A K] [Algebra A (𝓞 L)] [IsTorsionFree A (𝓞 L)] [Module.Finite A (𝓞 L)]
    [Algebra A L] [IsScalarTower A K L] [IsScalarTower A (𝓞 L) L]
    {x : 𝓞 L} (hx : K[(x : L)] = ⊤) (f : A[X]) (hf : aeval x f = 0) :
    aeval x f.derivative ∈ differentIdeal A (𝓞 L) := by
  obtain ⟨g, rfl⟩ : minpoly A x ∣ f := minpoly.isIntegrallyClosed_dvd (.of_finite A x) hf
  simpa using Ideal.mul_mem_right (aeval x g) _ (aeval_derivative_mem_differentIdeal A K L x hx)

namespace QuadField
open Complex Subalgebra
variable (d : ℕ) [Fact (d % 4 = 3)]

attribute [local simp] sqrtNegD_sq four_dvd_d_add_one

-- @betaK

lemma d_mem_differentIdeal : (d : 𝓞 (QuadField d)) ∈ differentIdeal ℤ (𝓞 (QuadField d)) := by
  -- @adjoin
  let f : ℤ[X] := X ^ 2 - X + (((d + 1) / 4 : ℕ) : ℤ[X])
  have root : aeval (betaK d) f = 0 := by
    simp only [f, map_add, map_sub, map_pow, aeval_X, map_natCast]
    linear_combination -betaK_mul_one_sub d
  have mem := derivative_mem ℚ (QuadField d) adjoin_eq_top f root
  have hg : aeval (betaK d) f.derivative = sqrtNegDInt d := by simp [f, map_ofNat]
  rw [hg] at mem
  simpa [← sq, sqrtNegDInt_sq] using Ideal.mul_mem_right (sqrtNegDInt d) _ mem

end QuadField

/-- For any cyclotomic extension of number fields the relative different contains q.
Multiply the derivative of X^q - 1 at ζ by ζ. -/
private lemma relative (q : ℕ) [NeZero q] (K L : Type*) [Field K] [Field L]
    [NumberField K] [NumberField L] [Algebra K L] [IsCyclotomicExtension {q} K L] :
    (q : 𝓞 L) ∈ differentIdeal (𝓞 K) (𝓞 L) := by
  have hζ := IsCyclotomicExtension.zeta_spec q K L
  let z : 𝓞 L := ⟨_, hζ.isIntegral (NeZero.pos q)⟩
  have gen : K[(z : L)] = ⊤ := IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have root : z ^ q = 1 := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_one]
    exact hζ.pow_eq_one
  have mem := derivative_mem K L gen (X ^ q - 1 : (𝓞 K)[X]) (by simp [root])
  simpa [derivative_X_pow, mul_assoc, ← pow_succ, Nat.sub_add_cancel (NeZero.pos q), root]
    using Ideal.mul_mem_right z _ mem

lemma conductor_mem_differentIdeal (d q : ℕ) [Fact (d % 4 = 3)] [NeZero q] :
    ((q * d : ℕ) : 𝓞 (CyclotomicField q (QuadField d))) ∈
      differentIdeal ℤ (𝓞 (CyclotomicField q (QuadField d))) := by
  let E := CyclotomicField q (QuadField d)
  rw [Nat.cast_mul, differentIdeal_eq_differentIdeal_mul_differentIdeal ℤ (𝓞 (QuadField d))]
  apply Ideal.mul_mem_mul (relative q (QuadField d) E)
  simpa using Ideal.mem_map_of_mem (algebraMap (𝓞 (QuadField d)) (𝓞 E))
    (QuadField.d_mem_differentIdeal d)

open Set Real

-- @rootDiscr

lemma range (d q : ℕ) [Fact (d % 4 = 3)] [Fact d.Prime] [NeZero q] :
    rootDiscr (CyclotomicField q (QuadField d)) ∈ Icc (1 : ℝ) (q * d : ℕ) :=
  rootDiscr_mem_Icc (mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero)
    (conductor_mem_differentIdeal d q)

end Quadratic
#print axioms Quadratic.range
