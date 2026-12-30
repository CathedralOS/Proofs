import HermitianDual

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Module
open scoped Classical InnerProductSpace

abbrev Places := E D →ₐ[ℚ] ℂ
abbrev Coordinates := EuclideanSpace ℂ (Places D × Fin (width D))

def arch : Minimum.Vector D →ₗ[ℚ] Coordinates D where
  toFun v := WithLp.toLp 2 fun p => p.1 (v p.2)
  map_add' v w := by ext p; exact map_add _ _ _
  map_smul' c v := by ext p; exact p.1.toLinearMap.map_smul c (v p.2)

theorem arch_inner (v y : Minimum.Vector D) :
    inner ℝ (arch D v) (arch D y) =
      (Algebra.trace ℚ (E D) (Star.star v ⬝ᵥ y) : ℝ) := by
  have id : inner ℂ (arch D v) (arch D y) =
      algebraMap ℚ ℂ (Algebra.trace ℚ (E D) (Star.star v ⬝ᵥ y)) := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type, trace_eq_sum_embeddings]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    rw [dotProduct, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    change σ (y i) * Star.star (σ (v i)) = σ (Star.star (v i) * y i)
    rw [map_mul, mul_comm]
    exact congrArg (· * σ (y i)) (IsCMField.complexEmbedding_complexConj _ σ.toRingHom (v i)).symm
  have re := congrArg Complex.re id
  rw [PiLp.inner_apply, Complex.re_sum] at re
  rw [PiLp.inner_apply]
  refine Eq.trans ?_ (re.trans (by simp))
  exact Finset.sum_congr rfl (fun _ _ => rfl)

theorem coordinate_le (v : Minimum.Vector D) (σ : E D →+* ℂ) (i : Fin (width D)) :
    ‖σ (v i)‖ ≤ ‖arch D v‖ := by
  let t : Places D := { σ with commutes' := fun _ => by simp }
  exact PiLp.norm_apply_le (arch D v) (t, i)

private theorem block {I J : Type} [Fintype I] [Fintype J]
    (u : EuclideanSpace ℂ (I × J)) (i : I) : ∑ j, ‖u (i,j)‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  exact Finset.single_le_sum (f := fun t : I => ∑ j, ‖u (t,j)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem energy_le (v : Minimum.Vector D) (σ : E D →+* ℂ) :
    energy D σ v ≤ ‖arch D v‖ ^ 2 := by
  let t : Places D := { σ with commutes' := fun _ => by simp }
  exact block (arch D v) t

end Inequality.Ramification.Pairing
end
