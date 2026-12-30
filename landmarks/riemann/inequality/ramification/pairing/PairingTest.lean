import ApproximateColumn

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

variable {r : ℕ} {X : Ambient D} {v : Minimum.Vector D}
    {u : Fin (width D) → A D} {j : Fin (width D)}

theorem near_inside (hr : Clears (r : O D) X.val)
    (hu : ∀ i, u i ∈ integers (E D))
    (near : embed D ∘ v = X.val.col j + (r : A D) • u) : Inside D X v := by
  have inv : (X⁻¹).val * X.val = 1 := X.property.1
  have col : (X⁻¹).val *ᵥ X.val.col j = (1 : Mat D (A D)).col j := by
    rw [← inv]
    rfl
  intro i
  rw [near, mulVec_add, col, mulVec_smul, ← smul_mulVec, Pi.add_apply]
  apply (integers (E D)).add_mem
  · change (1 : Mat D (A D)) i j ∈ integers (E D)
    by_cases eq : i = j <;> simp [Matrix.one_apply, eq]
  · apply (integers (E D)).sum_mem
    intro k _
    apply (integers (E D)).mul_mem _ (hu k)
    have h := Denominators.inverse D hr i k
    change embed D (r : E D) * _ ∈ _ at h
    rw [map_natCast] at h
    exact h

theorem test_entry (y : Minimum.Vector D) (hy : ∀ i, embed D (r : E D) * embed D (y i) ∈ integers (E D))
    (hu : ∀ i, u i ∈ integers (E D))
    (near : embed D ∘ v = X.val.col j + (r : A D) • u)
    (test : embed D (Star.star v ⬝ᵥ y) ∈ integers (E D)) :
    ((X⁻¹).val *ᵥ (embed D ∘ y)) j ∈ integers (E D) := by
  have eq : embed D (Star.star v ⬝ᵥ y) =
      Star.star (embed D ∘ v) ⬝ᵥ (embed D ∘ y) := by
    simp [dotProduct, map_sum, star_embed]
  rw [eq, near, star_add, add_dotProduct] at test
  have tail : Star.star ((r : A D) • u) ⬝ᵥ (embed D ∘ y) ∈ integers (E D) := by
    apply (integers (E D)).sum_mem
    intro i _
    have h := hy i
    rw [map_natCast] at h
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_natCast,
      Function.comp_apply, mul_assoc]
    exact (integers (E D)).mul_mem (star_integral (E D) (hu i)) h
  exact ((integers (E D)).add_mem_cancel_right tail).mp test

end Inequality.Ramification.Pairing
end
