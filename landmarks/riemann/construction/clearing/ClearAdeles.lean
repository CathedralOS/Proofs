import FiniteLattice
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.CharZero.Infinite

namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum Ideal

variable (K : Type) [Field K] [NumberField K]

/-- Any algebraic integer multiple of a denominator is also a denominator. -/
theorem clear_multiple {a b : 𝓞 K} (x : Adeles K) (dvd : a ∣ b)
    (h : diagonal K a.val * x ∈ integers K) : diagonal K b.val * x ∈ integers K := by
  obtain ⟨c, rfl⟩ := dvd
  change diagonal K (a.val * c.val) * x ∈ integers K
  rw [mul_comm a.val c.val, map_mul, mul_assoc]
  exact (integers K).mul_mem ((diagonal_iff K _).mpr ⟨c, rfl⟩) h

/-- Clear only the exceptional places of this adele. -/
theorem clear_adele (x : Adeles K) :
    ∃ d : 𝓞 K, d ≠ 0 ∧ diagonal K d.val * x ∈ integers K := by
  classical
  let bad := (Filter.eventually_cofinite.mp x.cofinite_mem_adicCompletionIntegers).toFinset
  choose b nz integral using fun v : HeightOneSpectrum (𝓞 K) =>
    adicCompletion.mul_nonZeroDivisor_mem_adicCompletionIntegers (K := K) v (x v)
  let d := ∏ v ∈ bad, b v
  refine ⟨d, Finset.prod_ne_zero_iff.mpr (fun v _ => nonZeroDivisors.ne_zero (nz v)), ?_⟩
  intro v
  change diagonal K d.val v * x v ∈ v.adicCompletionIntegers K
  by_cases hv : x v ∈ v.adicCompletionIntegers K
  · exact (v.adicCompletionIntegers K).mul_mem _ _ (coe_algebraMap_mem _ _ v d) hv
  have mem : v ∈ bad := by
    unfold bad
    rw [Set.Finite.mem_toFinset]
    exact hv
  obtain ⟨c, hc⟩ := (show b v ∣ d from Finset.dvd_prod_of_mem b mem)
  have hb : x v * diagonal K (b v).val v ∈ v.adicCompletionIntegers K := integral v
  rw [hc]
  change diagonal K ((b v).val * c.val) v * x v ∈ v.adicCompletionIntegers K
  rw [map_mul]
  change diagonal K (b v).val v * diagonal K c.val v * x v ∈ v.adicCompletionIntegers K
  rw [mul_comm _ (x v), ← mul_assoc]
  exact (v.adicCompletionIntegers K).mul_mem _ _ hb (coe_algebraMap_mem _ _ v c)

/-- One positive rational integer works simultaneously for a finite family. -/
theorem clear_family {ι : Type} [Finite ι] (v : ι → Adeles K) :
    ∃ r : ℕ, 0 < r ∧ ∀ i, diagonal K (r : K) * v i ∈ integers K := by
  let _ := Fintype.ofFinite ι
  choose d nz h using fun i => clear_adele K (v i)
  let D := ∏ i, d i
  let I := span {D}
  have nonzero : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => nz i
  have pos : 0 < I.absNorm :=
    Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (span_singleton_eq_bot.ne.mpr nonzero))
  refine ⟨I.absNorm, pos, fun i => ?_⟩
  have dvd : d i ∣ D := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  have mul : D ∣ (I.absNorm : 𝓞 K) := mem_span_singleton.mp (absNorm_mem I)
  have cast (n : ℕ) : (n : 𝓞 K).val = (n : K) := map_natCast (algebraMap (𝓞 K) K) n
  have good := clear_multiple K (v i) (dvd.trans mul) (h i)
  rw [cast] at good
  exact good

end Quadratic.Level.Finite
