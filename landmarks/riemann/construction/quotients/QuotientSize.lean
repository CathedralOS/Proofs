import FiniteQuotient
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.RingTheory.Ideal.Norm.AbsNorm

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable (K : Type) [Field K] [NumberField K] {t : 𝓞 K}

def diagonalReduction (t : 𝓞 K) : 𝓞 K →+* Residues K t :=
  RingHom.pi fun v => (Ideal.Quotient.mk (localIdeal K t v)).comp
    (algebraMap (𝓞 K) (v.adicCompletionIntegers K))

theorem diagonal_kernel (ht : t ≠ 0) :
    RingHom.ker (diagonalReduction K t) = span {t} := by
  ext a
  rw [RingHom.mem_ker, mem_span_singleton]
  change reduce K t (integer K a) = 0 ↔ _
  have nz : t.val ≠ 0 := fun h => ht (RingOfIntegers.ext h)
  rw [reduce_zero_iff]
  change diagonal K a.val ∈ scaled K t.val ↔ _
  rw [diagonal_scaled_iff K nz]
  exact ⟨fun ⟨q, eq⟩ => ⟨q, RingOfIntegers.ext eq⟩, fun ⟨q, eq⟩ =>
    ⟨q, congrArg (fun r : 𝓞 K => r.val) eq⟩⟩

private theorem local_val (v : Place K) (a : 𝓞 K) :
    Valued.v (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)
      (algebraMap (𝓞 K) (v.adicCompletionIntegers K) a)) = v.intValuation a :=
  (valuedAdicCompletion_eq_valuation' v a.val).trans (valuation_of_algebraMap (K := K) v a)

/-- The exponent of each prime is exactly its multiplicity in the level. -/
theorem local_kernel (ht : t ≠ 0) (v : Place K) (a : 𝓞 K) :
    algebraMap (𝓞 K) (v.adicCompletionIntegers K) a ∈ localIdeal K t v ↔
      a ∈ v.asIdeal ^ multiplicity v.asIdeal (span {t}) := by
  rw [localIdeal, mem_span_singleton]
  change algebraMap (𝓞 K) (v.adicCompletionIntegers K) t ∣ _ ↔ _
  rw [(adicCompletionIntegers.integers K v).dvd_iff_le, local_val, local_val,
    v.intValuation_eq_exp_neg_multiplicity ht, v.intValuation_le_pow_iff_mem]

theorem diagonal_surjective (ht : t ≠ 0) : Function.Surjective (diagonalReduction K t) := by
  intro y
  obtain ⟨x, rfl⟩ := reduce_surjective K t y
  let S := {v : Place K | t ∈ v.asIdeal}
  have : Finite S := (finite_support K ht).to_subtype
  let I (v : S) := v.val.asIdeal ^ multiplicity v.val.asIdeal (span {t})
  have pair : Pairwise (Function.onFun IsCoprime I) := by
    intro v w ne
    exact v.val.isCoprime_pow_of_ne w.val (fun eq => ne (Subtype.ext eq)) _ _
  choose a ha using fun v : S => approximate_mod K ht v.val (evaluate K v.val x)
  obtain ⟨r, hr⟩ := Ideal.exists_forall_sub_mem_ideal pair a
  refine ⟨r, ?_⟩
  funext v
  let f := algebraMap (𝓞 K) (v.adicCompletionIntegers K)
  change Ideal.Quotient.mk (localIdeal K t v) (f r) =
    Ideal.Quotient.mk (localIdeal K t v) (evaluate K v x)
  rw [Ideal.Quotient.eq]
  by_cases hv : t ∈ v.asIdeal
  · let w : S := ⟨v, hv⟩
    have close : f r - f (a w) ∈ localIdeal K t v := by
      rw [← map_sub]
      exact (local_kernel K ht v _).mpr (hr w)
    rw [← sub_add_sub_cancel (f r) (f (a w)) (evaluate K v x)]
    exact (localIdeal K t v).add_mem close (ha w)
  · exact mem_span_singleton.mpr (unit_away K t v hv).dvd

def residueEquiv (ht : t ≠ 0) : (𝓞 K ⧸ span {t}) ≃+* Residues K t :=
  (Ideal.quotEquivOfEq (diagonal_kernel K ht).symm).trans
    (RingHom.quotientKerEquivOfSurjective (diagonal_surjective K ht))

theorem card_quotient (ht : t ≠ 0) :
    Nat.card (Residues K t) = Ideal.absNorm (Ideal.span {t}) := by
  rw [Ideal.absNorm_eq_natCard]
  exact Nat.card_congr (residueEquiv K ht).symm.toEquiv

end Quadratic.Level.Finite
