import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

noncomputable section
namespace Inequality.Ramification.Pairing
open Module Submodule
open scoped InnerProductSpace

variable {V H : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Module ℚ H] [IsScalarTower ℚ ℝ H]
    (j : V →ₗ[ℚ] H) (B : V → V → ℚ)
    (value : ∀ v z, inner ℝ (j v) (j z) = (B v z : ℝ))

include value

/-- A rational pairing inherited from a Euclidean space represents
    every rational linear functional on a finite dimensional space. -/
theorem represent (inj : Function.Injective j) (f : Module.Dual ℚ V) :
    ∃ z, ∀ v, B v z = f v := by
  let A : V →ₗ[ℚ] Module.Dual ℚ V := LinearMap.mk₂ ℚ (fun z v => B v z)
    (by
      intro x y v
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_add, ← value, ← value, ← value, map_add, inner_add_right])
    (by
      intro q x v
      apply Rat.cast_injective (α := ℝ)
      rw [smul_eq_mul, Rat.cast_mul, ← value, ← value, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_right])
    (by
      intro z x y
      apply Rat.cast_injective (α := ℝ)
      rw [Rat.cast_add, ← value, ← value, ← value, map_add, inner_add_left])
    (by
      intro q z x
      apply Rat.cast_injective (α := ℝ)
      rw [smul_eq_mul, Rat.cast_mul, ← value, ← value, map_smul,
        ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left])
  have surj : Function.Surjective A := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := A) (by rw [Subspace.dual_finrank_eq])).mp
    apply (injective_iff_map_eq_zero A).mpr
    intro z hz
    have zero : B z z = 0 := DFunLike.congr_fun hz z
    have h := value z z
    rw [zero, Rat.cast_zero, real_inner_self_eq_norm_sq] at h
    exact inj (by rw [map_zero]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h))
  obtain ⟨z, hz⟩ := surj f
  exact ⟨z, fun v => DFunLike.congr_fun hz v⟩

omit value [Module.Finite ℚ V] in
theorem rational_form (y : H) (q : ∀ v, ∃ c : ℚ, (c : ℝ) = inner ℝ (j v) y) :
    ∃ f : Module.Dual ℚ V, ∀ v, (f v : ℝ) = inner ℝ (j v) y := by
  choose g hg using q
  refine ⟨{ toFun := g, map_add' := ?_, map_smul' := ?_ }, hg⟩
  · intro v w
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add, hg, hg, hg, map_add, inner_add_left]
  · intro c v
    change g (c • v) = c * g v
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_mul, hg, hg, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, real_inner_smul_left]

end Inequality.Ramification.Pairing
end
