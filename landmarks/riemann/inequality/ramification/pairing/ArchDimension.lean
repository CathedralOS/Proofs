import ArchSpace

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Module Submodule
open scoped Classical InnerProductSpace

private theorem span_dimension {V H : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [AddCommGroup H] [Module ℚ H] [Module ℝ H] [IsScalarTower ℚ ℝ H] [Module.Finite ℝ H]
    (j : V →ₗ[ℚ] H) : finrank ℝ (span ℝ (Set.range j)) ≤ finrank ℚ V := by
  let b := finBasis ℚ V
  let S := Set.range (j ∘ b)
  have small : span ℝ (Set.range j) ≤ span ℝ S := by
    apply span_le.mpr
    rintro _ ⟨v, rfl⟩
    rw [← b.sum_repr v, map_sum]
    apply sum_mem
    intro i _
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ]
    exact smul_mem _ _ (subset_span (Set.mem_range_self (f := j ∘ b) i))
  apply (Submodule.finrank_mono small).trans
  apply (finrank_span_le_card S).trans
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le (j ∘ b)).trans (Fintype.card_fin _).le

private theorem vector_dimension (K : Type) [Field K] [Algebra ℚ K] [Module.Finite ℚ K] (n : ℕ) :
    finrank ℚ (Fin n → K) = finrank ℚ K * n := by
  rw [Module.finrank_pi_fintype]
  simp [mul_comm]

theorem dimension :
    let _ := Quadratic.fields cutoff
    finrank ℝ (Space D) ≤ 2 * D.f * width D := by
  let _ := Quadratic.fields cutoff
  exact (span_dimension (arch D)).trans_eq
    ((vector_dimension (E D) (width D)).trans (congrArg (· * width D) (Quadratic.Level.degree D)))


end Inequality.Ramification.Pairing
end
