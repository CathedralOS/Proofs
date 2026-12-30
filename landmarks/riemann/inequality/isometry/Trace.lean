noncomputable section
namespace Inequality.Isometry
open Finset Module LinearMap New Complex
open scoped InnerProductSpace

variable {G S T : Type} [Group G] [Fintype G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {ρ : Representation ℂ G T} {B : S →ₗ[ℂ] T} {b : ℝ}
  {A : Translates ρ B}

namespace Factor
variable (a : Factor A b)

-- Keep the full square-root saving b⁻⁶ from the b⁻¹² aggregate.
theorem trace_error (bp : 0 < b) :
    (LinearMap.trace ℂ S a.average).re ≤ (b ^ 6)⁻¹ * finrank ℂ S := by
  have one : hilbertSchmidtNorm (1 : End ℂ S) ^ 2 = finrank ℂ S := by
    simp [hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S)]
  have tr : LinearMap.trace ℂ S a.average =
      ⟪hilbertSchmidtVector 1, hilbertSchmidtVector a.average⟫_ℂ := by
    rw [inner_hilbertSchmidtVector, End.one_eq_id, LinearMap.adjoint_id, LinearMap.id_comp]
  rw [tr]
  refine (re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  change (hilbertSchmidtNorm (1 : End ℂ S) * hilbertSchmidtNorm a.average) ^ 2 ≤ _
  rw [mul_pow, one]
  exact (mul_le_mul_of_nonneg_left a.average_bound (Nat.cast_nonneg (finrank ℂ S))).trans_eq
    (by ring)

theorem prime (bp : 0 < b) :
    hilbertSchmidtNorm (a.bad.projector ρ ∘ₗ B) ^ 2 ≤
      ((b ^ 4)⁻¹ + (b ^ 6)⁻¹) * finrank ℂ S := by
  let e := a.bad.projector ρ
  have he : e.IsSymmetricProjection := a.bad.projection A.unitary
  have idem : (e ∘ₗ B).adjoint ∘ₗ e ∘ₗ B = B.adjoint ∘ₗ e ∘ₗ B := by
    rw [LinearMap.adjoint_comp, he.isSymmetric.adjoint_eq, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc B e e, ← End.mul_eq_comp, he.isIdempotentElem.eq]
  have expand : B.adjoint ∘ₗ e ∘ₗ B =
      ∑ g, a.bad.c g • (B.adjoint ∘ₗ ρ g ∘ₗ B) := by
    ext1 v
    simp [e, Coefficients.projector_apply]
  have trace : ∑ g, a.bad.c g * LinearMap.trace ℂ S (A.R g) =
      (finrank ℂ S : ℂ) * ∑ g, a.bad.c g * A.ψ g := by
    rw [mul_sum]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : a.bad.c g = 0
    · simp [h]
    · rw [a.trace g h, mul_left_comm]
  have eq : hilbertSchmidtNorm (e ∘ₗ B) ^ 2 =
      (∑ g, a.bad.c g * LinearMap.trace ℂ S (A.R g)).re +
      (LinearMap.trace ℂ S a.average).re := by
    rw [← ofReal_re (_ ^ 2), hilbertSchmidtNorm_sq_eq_trace, idem, expand, ← add_re]
    simp [average, residual, mul_sub]
  have main : ((finrank ℂ S : ℂ) * ∑ g, a.bad.c g * A.ψ g).re ≤
      (b ^ 4)⁻¹ * finrank ℂ S := by
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_natCast, mul_comm]
    exact mul_le_mul_of_nonneg_right (a.bad.pair_bound bp a.rare A.energy) (by positivity)
  rw [eq, trace, add_mul]
  exact add_le_add main (a.trace_error bp)

end Factor
end Inequality.Isometry
end
