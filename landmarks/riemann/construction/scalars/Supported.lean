import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Basic

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (n : 𝓞 K)

local notation "A" => FiniteAdeleRing (𝓞 K) K

/-- The component of x at primes dividing n, extended by 1 elsewhere. -/
def insertAt : K →* A where
  toFun x := ⟨fun v => if n ∈ v.asIdeal then algebraMap K A x v else 1, by
    filter_upwards [(algebraMap K A x).cofinite_mem_adicCompletionIntegers] with v hv
    split
    · exact hv
    · exact (v.adicCompletionIntegers K).one_mem⟩
  map_one' := by
    apply FiniteAdeleRing.ext
    intro v
    change (if n ∈ v.asIdeal then algebraMap K A 1 v else 1) = 1
    rw [map_one]
    split <;> rfl
  map_mul' x y := by
    apply FiniteAdeleRing.ext
    intro v
    change (if n ∈ v.asIdeal then algebraMap K A (x * y) v else 1) =
      (if n ∈ v.asIdeal then algebraMap K A x v else 1) *
      (if n ∈ v.asIdeal then algebraMap K A y v else 1)
    rw [map_mul]
    split
    · rfl
    · exact (one_mul _).symm

theorem atLevel (x : K) {v : HeightOneSpectrum (𝓞 K)} (h : n ∈ v.asIdeal) :
    insertAt n x v = algebraMap K A x v := ite_eq_left h

theorem away (x : K) {v : HeightOneSpectrum (𝓞 K)} (h : n ∉ v.asIdeal) :
    insertAt n x v = 1 := ite_eq_right h

/-- A good denominator has unit valuation at every prime over n. -/
theorem regular {b : 𝓞 K}
    (hb : IsUnit (Ideal.Quotient.mk (Ideal.span {n}) b))
    (v : HeightOneSpectrum (𝓞 K)) (h : n ∈ v.asIdeal) :
    v.valuation K b.val = 1 := by
  apply (valuation_eq_one_iff_notMem (K := K) v).mpr
  intro mem
  have le : Ideal.span {n} ≤ v.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h)
  have unit := hb.map (Ideal.Quotient.factor le)
  rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem.mpr mem] at unit
  exact not_isUnit_zero unit

end Quadratic.Level.Finite
end
