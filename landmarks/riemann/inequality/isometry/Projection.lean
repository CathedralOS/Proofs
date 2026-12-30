noncomputable section
namespace Inequality.Isometry
open Finset Module LinearMap New
open scoped InnerProductSpace

variable {G S T : Type} [Group G] [Fintype G]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {ρ : Representation ℂ G T} {B : S →ₗ[ℂ] T} {b : ℝ}
  {A : Translates ρ B}

namespace Coefficients
variable (x y : Coefficients G)

omit [FiniteDimensional ℂ T] in
theorem commute (g : G) : Commute (x.projector ρ) (ρ g) := by
  change x.projector ρ * ρ g = ρ g * x.projector ρ
  rw [projector, sum_mul, mul_sum]
  symm
  refine Fintype.sum_equiv (MulAut.conj g) _ _ fun s => ?_
  rw [EquivLike.coe_coe, MulAut.conj_apply, x.central, smul_mul_assoc, mul_smul_comm,
      ← map_mul, ← map_mul, inv_mul_cancel_right]

omit [FiniteDimensional ℂ T] in
theorem pair : Commute (x.projector ρ) (y.projector ρ) := by
  change x.projector ρ * y.projector ρ = y.projector ρ * x.projector ρ
  rw [show y.projector ρ = ∑ t, y.c t • ρ t from rfl, mul_sum, sum_mul]
  refine sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, (x.commute (ρ := ρ) g).eq]

end Coefficients

def good (a : Factor A b) : End ℂ T := 1 - a.bad.projector ρ

theorem good_projection (a : Factor A b) :
    (good a).IsSymmetricProjection := by
  have h := a.bad.projection A.unitary
  exact ⟨h.isIdempotentElem.one_sub, IsSymmetric.one.sub h.isSymmetric⟩

def both (a : Fin 2 → Factor A b) : End ℂ T := good (a 0) * good (a 1)

theorem both_projection (a : Fin 2 → Factor A b) :
    (both a).IsSymmetricProjection := by
  have commute : Commute (good (a 0)) (good (a 1)) :=
    (Commute.one_left _).sub_left ((Commute.one_right _).sub_right ((a 0).bad.pair (a 1).bad))
  have p := good_projection (a 0)
  have q := good_projection (a 1)
  constructor
  · exact Transported.product_idempotent (End ℂ T) (· * ·) (· = ·)
      (fun _ _ _ => Eq.trans) (fun x _ _ => congrArg (x * ·)) (fun _ _ z => congrArg (· * z))
      mul_assoc (fun x y z => (mul_assoc x y z).symm)
      (good (a 0)) (good (a 1)) commute.eq.symm p.isIdempotentElem.eq q.isIdempotentElem.eq
  · apply (LinearMap.isSymmetric_iff_isSelfAdjoint (both a)).mpr
    exact Transported.product_symmetric (End ℂ T) (· * ·) LinearMap.adjoint (· = ·)
      (fun _ _ _ => Eq.trans) (fun _ _ _ _ => congrArg₂ (· * ·)) LinearMap.adjoint_comp
      (good (a 0)) (good (a 1)) commute.eq.symm p.isSymmetric.adjoint_eq q.isSymmetric.adjoint_eq

theorem both_commute (a : Fin 2 → Factor A b) (g : G) : Commute (both a) (ρ g) :=
  ((Commute.one_left _).sub_left ((a 0).bad.commute g)).mul_left
    ((Commute.one_left _).sub_left ((a 1).bad.commute g))

theorem near (a : Fin 2 → Factor A b) (hb : 2 ≤ b) :
    IsNearIsometry (both a ∘ₗ B) (3 * (b ^ 4)⁻¹) := by
  have bp := two_pos.trans_le hb
  have source : IsNearIsometry B (b ^ 6)⁻¹ := by
    apply isNearIsometry_of_hilbertSchmidtNorm_le (by positivity)
    exact (a 0).defect.trans_eq (by ring)
  have miss (i : Fin 2) : hilbertSchmidtNorm ((1 - good (a i)) ∘ₗ B) ^ 2 ≤
      ((b ^ 4)⁻¹ + (b ^ 6)⁻¹) * finrank ℂ S := by
    simpa only [good, sub_sub_cancel] using (a i).prime bp
  have loss : hilbertSchmidtNorm ((1 - both a) ∘ₗ B) ^ 2 ≤
      2 * ((b ^ 4)⁻¹ + (b ^ 6)⁻¹) * finrank ℂ S := by
    refine (hilbertSchmidtNorm_one_sub_mul_comp_sq_le
      (good_projection (a 0)) (good (a 1)) B).trans ?_
    linarith only [miss 0, miss 1]
  apply (source.proj_comp (both_projection a) loss).mono
  field_simp
  nlinarith

end Inequality.Isometry
end
