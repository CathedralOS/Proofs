import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Complex.Basic

noncomputable section
namespace Inequality.Ramification.Pairing
open Submodule
open scoped Classical

variable {K ι U : Type} [Field K] [Fintype ι] [AddCommGroup U] [Module ℝ U]
    (σ : K →+* ℂ) (eval : ι → U →ₗ[ℝ] ℂ) (place : (ι → K) → U)
    (coordinate : ∀ v i, eval i (place v) = σ (v i))

/-- Extend a K-linear functional by reading the coordinates of one
    embedding block through real-linear maps. -/
def extendAt (φ : (ι → K) →ₗ[K] K) : U →ₗ[ℝ] ℂ :=
  ∑ i, σ (φ (Pi.single i 1)) • eval i

include coordinate

theorem extend_place (φ : (ι → K) →ₗ[K] K) (v : ι → K) :
    extendAt σ eval φ (place v) = σ (φ v) := by
  have decomp : φ v = ∑ i, v i * φ (Pi.single i 1) := by
    simpa using congrArg φ (pi_eq_sum_univ' v)
  rw [decomp, map_sum, extendAt, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by
    rw [LinearMap.smul_apply, coordinate, smul_eq_mul, map_mul, mul_comm]

/-- Real spanning in the archimedean image forces spanning over K. -/
theorem field_span {S : Set (ι → K)} (h : span ℝ (place '' S) = ⊤) :
    span K S = ⊤ := by
  by_contra proper
  obtain ⟨φ, ne, vanishes⟩ :=
    (span K S).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr proper)
  have zero : extendAt σ eval φ = 0 := by
    apply LinearMap.ext_on h
    rintro _ ⟨v, hv, rfl⟩
    rw [extend_place σ eval place coordinate, LinearMap.mem_ker.mp (vanishes (subset_span hv)),
      map_zero, LinearMap.zero_apply]
  apply ne
  apply LinearMap.ext
  intro v
  apply σ.injective
  rw [← extend_place σ eval place coordinate, zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

end Inequality.Ramification.Pairing
end
