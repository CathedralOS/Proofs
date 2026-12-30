import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing
import Mathlib.NumberTheory.NumberField.Basic

noncomputable section
namespace Quadratic.Level.Finite
open NumberField IsDedekindDomain HeightOneSpectrum

variable (K : Type) [Field K] [NumberField K]

abbrev Adeles := FiniteAdeleRing (𝓞 K) K
abbrev diagonal : K →+* Adeles K := algebraMap K (Adeles K)

/-- Integral at every finite place. -/
def integers : Subring (Adeles K) where
  carrier := {x | ∀ v, x v ∈ v.adicCompletionIntegers K}
  zero_mem' v := (v.adicCompletionIntegers K).zero_mem
  one_mem' v := (v.adicCompletionIntegers K).one_mem
  add_mem' {x y} hx hy v := (v.adicCompletionIntegers K).add_mem (x v) (y v) (hx v) (hy v)
  neg_mem' {x} hx v := (v.adicCompletionIntegers K).neg_mem (x v) (hx v)
  mul_mem' {x y} hx hy v := (v.adicCompletionIntegers K).mul_mem (x v) (y v) (hx v) (hy v)

/-- The image of the integral adeles under multiplication by s. -/
def scaled (s : K) : AddSubgroup (Adeles K) :=
  (integers K).toAddSubgroup.map (AddMonoidHom.mulLeft (diagonal K s))

theorem diagonal_iff (x : K) :
    diagonal K x ∈ integers K ↔ ∃ q : 𝓞 K, x = q.val := by
  constructor
  · intro h
    have all (v : HeightOneSpectrum (𝓞 K)) : v.valuation K x ≤ 1 := by
      rw [← valuedAdicCompletion_eq_valuation' v x]
      exact (mem_adicCompletionIntegers _ _ v).mp (h v)
    obtain ⟨q, hq⟩ := mem_integers_of_valuation_le_one K x all
    exact ⟨q, hq.symm⟩
  · rintro ⟨q, rfl⟩ v
    exact coe_algebraMap_mem _ _ v q

theorem scaled_iff {s : K} (hs : s ≠ 0) (x : Adeles K) :
    x ∈ scaled K s ↔ diagonal K s⁻¹ * x ∈ integers K := by
  change (∃ y ∈ integers K, diagonal K s * y = x) ↔ _
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul]
  · intro h
    exact ⟨_, h, by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hs, map_one, one_mul]⟩

theorem diagonal_scaled_iff {s : K} (hs : s ≠ 0) (x : K) :
    diagonal K x ∈ scaled K s ↔ ∃ q : 𝓞 K, x = s * q.val := by
  rw [scaled_iff K hs, ← map_mul, diagonal_iff]
  exact exists_congr fun _ => inv_mul_eq_iff_eq_mul₀ hs

end Quadratic.Level.Finite
end
