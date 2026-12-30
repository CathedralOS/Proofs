/-
The integral approximation step adapts grh-lean commit
72fead102f663d5c7a407964a13dc0cf9d977207, grh/src/Lib/Adelic/Adeles/Basic.lean
(lines 537–562), Apache-2.0 (see LICENSE). Here the precision is chosen from
the actual principal ideal, retaining every power of each prime.
-/
import FiniteReduction

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum Ideal WithZeroTopology

variable (K : Type) [Field K] [NumberField K] {t : 𝓞 K}

private theorem at_field (v : Place K) (y : K) :
    Valued.v (algebraMap K (v.adicCompletion K) y) = v.valuation K y :=
  valuedAdicCompletion_eq_valuation' v y

/-- A global integer can represent any local integer modulo t. -/
theorem approximate_mod (ht : t ≠ 0) (v : Place K) (x : v.adicCompletionIntegers K) :
    ∃ a : 𝓞 K, algebraMap (𝓞 K) (v.adicCompletionIntegers K) a - x ∈ localIdeal K t v := by
  let γ := Valued.v (algebraMap K (v.adicCompletion K) t.val)
  have pos : 0 < γ := by
    rw [show γ = v.valuation K t.val from at_field K v t.val]
    exact (v.valuation K).pos_iff.mpr (fun h => ht (RingOfIntegers.ext h))
  have cv := Valued.continuous_valuation_of_surjective (v.valuedAdicCompletion_surjective K)
  have ball : IsOpen {z : v.adicCompletion K | Valued.v (z - x.val) < γ ∧
      z ∈ v.adicCompletionIntegers K} :=
    (isOpen_lt (cv.comp (continuous_sub_right x.val)) continuous_const).inter (Valued.isOpen_integer _)
  obtain ⟨y, close, integral⟩ := (v.denseRange_algebraMap K).exists_mem_open ball
    ⟨x.val, by simpa using pos, x.property⟩
  have hy : v.valuation K y ≤ 1 := by
    rw [← at_field]
    exact (mem_adicCompletionIntegers _ _ v).mp integral
  obtain ⟨a, ha⟩ := v.exists_valuation_sub_lt_of_integer hy (Units.mk0 γ pos.ne')
  rw [← at_field] at ha
  have near : Valued.v (algebraMap K (v.adicCompletion K) a.val - x.val) < γ := by
    simpa only [map_sub, sub_add_sub_cancel, Units.val_mk0] using Valued.v.map_add_lt ha close
  refine ⟨a, mem_span_singleton.mpr ?_⟩
  exact (adicCompletionIntegers.integers K v).dvd_of_le near.le

/-- Factor the local reduction through the finite global quotient. -/
theorem finite_local (ht : t ≠ 0) (v : Place K) :
    Finite ((v.adicCompletionIntegers K) ⧸ localIdeal K t v) := by
  let f := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  let g := (Ideal.Quotient.mk (localIdeal K t v)).comp f
  have kernel (a : 𝓞 K) (ha : a ∈ span {t}) : g a = 0 := by
    rw [show g a = Ideal.Quotient.mk (localIdeal K t v) (f a) from rfl,
      Ideal.Quotient.eq_zero_iff_mem, localIdeal, mem_span_singleton]
    exact map_dvd f (mem_span_singleton.mp ha)
  have : Finite (𝓞 K ⧸ span {t}) :=
    Ring.HasFiniteQuotients.finiteQuotient (span_singleton_eq_bot.ne.mpr ht)
  apply Finite.of_surjective (Ideal.Quotient.lift (span {t}) g kernel)
  intro y
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := approximate_mod K ht v x
  exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.mpr ha⟩

/-- Restriction to the support is injective, since all other coordinates vanish. -/
theorem finite_quotient (ht : t ≠ 0) : Finite (Residues K t) := by
  let S := {v : Place K | t ∈ v.asIdeal}
  have : Finite S := (finite_support K ht).to_subtype
  have (v : S) : Finite ((v.val.adicCompletionIntegers K) ⧸ localIdeal K t v.val) :=
    finite_local K ht v.val
  let restrict : Residues K t → ((v : S) → (v.val.adicCompletionIntegers K) ⧸ localIdeal K t v.val) :=
    fun x v => x v.val
  apply Finite.of_injective restrict
  intro x y h
  funext v
  by_cases hv : t ∈ v.asIdeal
  · exact congrFun h ⟨v, hv⟩
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x v)
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (y v)
  rw [← ha, ← hb, Ideal.Quotient.eq, localIdeal, mem_span_singleton]
  exact (unit_away K t v hv).dvd

end Quadratic.Level.Finite
