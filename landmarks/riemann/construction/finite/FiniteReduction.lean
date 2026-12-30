import FiniteLattice
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable (K : Type) [Field K] [NumberField K]
abbrev Place := HeightOneSpectrum (𝓞 K)

def evaluate (v : Place K) : integers K →+* v.adicCompletionIntegers K where
  toFun x := ⟨x.val v, x.property v⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

-- An arbitrary family of integral components is an integral adele.
def assemble (x : ∀ v : Place K, v.adicCompletionIntegers K) : integers K :=
  ⟨⟨fun v => (x v).val, Filter.Eventually.of_forall fun v => (x v).property⟩,
    fun v => (x v).property⟩

def integer (s : 𝓞 K) : integers K :=
  ⟨diagonal K s.val, (diagonal_iff K _).mpr ⟨s, rfl⟩⟩

def localIdeal (s : 𝓞 K) (v : Place K) : Ideal (v.adicCompletionIntegers K) :=
  span {evaluate K v (integer K s)}

abbrev Residues (s : 𝓞 K) :=
  (v : Place K) → (v.adicCompletionIntegers K) ⧸ localIdeal K s v

def reduce (s : 𝓞 K) : integers K →+* Residues K s :=
  RingHom.pi fun v => (Ideal.Quotient.mk (localIdeal K s v)).comp (evaluate K v)

theorem reduce_surjective (s : 𝓞 K) : Function.Surjective (reduce K s) := by
  intro x
  choose y hy using fun v => Ideal.Quotient.mk_surjective (x v)
  exact ⟨assemble K y, funext hy⟩

theorem reduce_zero_iff (s : 𝓞 K) (x : integers K) :
    reduce K s x = 0 ↔ x.val ∈ scaled K s.val := by
  have coordinates : reduce K s x = 0 ↔
      ∀ v, evaluate K v (integer K s) ∣ evaluate K v x := by
    rw [funext_iff]
    exact forall_congr' fun v => (Ideal.Quotient.eq_zero_iff_mem).trans mem_span_singleton
  rw [coordinates]
  change _ ↔ ∃ y ∈ integers K, diagonal K s.val * y = x.val
  constructor
  · intro h
    choose y hy using h
    exact ⟨(assemble K y).val, (assemble K y).property,
      FiniteAdeleRing.ext K fun v => congrArg Subtype.val (hy v).symm⟩
  · rintro ⟨y, hy, e⟩ v
    exact ⟨evaluate K v ⟨y, hy⟩, Subtype.ext (congrArg (fun z : Adeles K => z v) e.symm)⟩

theorem ker_reduce (s : 𝓞 K) : RingHom.ker (reduce K s) = span {integer K s} := by
  ext x
  rw [RingHom.mem_ker, reduce_zero_iff, mem_span_singleton]
  change (∃ y ∈ integers K, diagonal K s.val * y = x.val) ↔ _
  exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, Subtype.ext e.symm⟩,
    fun ⟨y, e⟩ => ⟨y.val, y.property, congrArg Subtype.val e.symm⟩⟩

def quotient (s : 𝓞 K) : (integers K) ⧸ span {integer K s} ≃+* Residues K s :=
  (Ideal.quotEquivOfEq (ker_reduce K s).symm).trans
    (RingHom.quotientKerEquivOfSurjective (reduce_surjective K s))

theorem unit_away (s : 𝓞 K) (v : Place K) (hv : s ∉ v.asIdeal) :
    IsUnit (evaluate K v (integer K s)) := by
  rw [adicCompletionIntegers.isUnit_iff_valued_eq_one]
  change Valued.v (s.val : v.adicCompletion K) = 1
  rw [valuedAdicCompletion_eq_valuation']
  exact (valuation_of_algebraMap (K := K) v s).trans (intValuation_eq_one_iff.mpr hv)

theorem finite_support {s : 𝓞 K} (hs : s ≠ 0) :
    {v : Place K | s ∈ v.asIdeal}.Finite := by
  refine (Ideal.finite_factors (span_singleton_eq_bot.ne.mpr hs)).subset ?_
  intro v hv
  exact Ideal.dvd_iff_le.mpr ((span_singleton_le_iff_mem _).mpr hv)

theorem reductions_iff (s : 𝓞 K) (x : integers K) :
    x.val ∈ scaled K s.val ↔ ∀ v : Place K, s ∈ v.asIdeal → reduce K s x v = 0 := by
  rw [← reduce_zero_iff, funext_iff]
  refine ⟨fun h v _ => h v, fun h v => ?_⟩
  by_cases hv : s ∈ v.asIdeal
  · exact h v hv
  · change Ideal.Quotient.mk (localIdeal K s v) (evaluate K v x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, localIdeal, mem_span_singleton]
    exact (unit_away K s v hv).dvd

end Quadratic.Level.Finite
end
