noncomputable section
namespace Inequality.Isometry
open Finset Module LinearMap New
open scoped InnerProductSpace

-- Coefficients of the bad idempotent, extended by zero from one
-- direct factor to the whole group.
structure Coefficients (G : Type) [Group G] [Fintype G] where
  c : G → ℂ
  square : ∀ g, ∑ s, c s * c (s⁻¹ * g) = c g
  hermitian : ∀ s, c s⁻¹ = starRingEnd ℂ (c s)
  central : ∀ a s, c (a * s * a⁻¹) = c s

namespace Coefficients
variable {G V : Type} [Group G] [Fintype G] (x : Coefficients G)
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]

theorem square_sum (f : G → V) :
    ∑ s, x.c s • ∑ t, x.c t • f (s * t) = ∑ g, x.c g • f g := by
  simp_rw [Finset.smul_sum, smul_smul]
  calc
    _ = ∑ s, ∑ g, (x.c s * x.c (s⁻¹ * g)) • f g := by
      refine sum_congr rfl fun s _ => Fintype.sum_equiv (Equiv.mulLeft s) _ _ (fun t => ?_)
      simp
    _ = _ := by rw [sum_comm]; simp only [← Finset.sum_smul, x.square]

def act (f : G → V) (g : G) : V := ∑ t, x.c t • f (g * t)

theorem act_twice (f : G → V) : x.act (x.act f) = x.act f := by
  funext g
  simpa only [act, mul_assoc] using x.square_sum (fun t => f (g * t))

theorem symmetric (f h : G → V) :
    ∑ g, ⟪x.act f g, h g⟫_ℂ = ∑ g, ⟪f g, x.act h g⟫_ℂ := by
  simp only [act, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  rw [sum_comm, sum_comm (f := fun g t => x.c t * ⟪f g, h (g * t)⟫_ℂ)]
  refine Fintype.sum_equiv (Equiv.inv G) _ _ fun t => ?_
  refine Fintype.sum_equiv (Equiv.mulRight t) _ _ fun g => ?_
  simp [x.hermitian]

theorem contraction (f : G → V) : ∑ g, ‖x.act f g‖ ^ 2 ≤ ∑ g, ‖f g‖ ^ 2 := by
  have h := x.symmetric (x.act f) f
  rw [x.act_twice] at h
  have eq : ∑ g, (⟪x.act f g, f g⟫_ℂ).re = ∑ g, ‖x.act f g‖ ^ 2 := by
    have hh := congrArg Complex.re h
    rw [Complex.re_sum, Complex.re_sum] at hh
    exact hh.trans (sum_congr rfl (fun g _ => inner_self_eq_norm_sq (𝕜 := ℂ) _))
  have bound : ∑ g, 2 * (⟪x.act f g, f g⟫_ℂ).re ≤ ∑ g, (‖x.act f g‖ ^ 2 + ‖f g‖ ^ 2) := by
    refine sum_le_sum fun g _ => ?_
    have h0 := sq_nonneg ‖x.act f g - f g‖
    rw [norm_sub_sq (𝕜 := ℂ)] at h0
    change 0 ≤ ‖x.act f g‖ ^ 2 - 2 * (⟪x.act f g, f g⟫_ℂ).re + ‖f g‖ ^ 2 at h0
    linarith only [h0]
  rw [← mul_sum, eq, sum_add_distrib] at bound
  linarith only [bound]

theorem mass : ∑ s, ‖x.c s‖ ^ 2 = (x.c 1).re := by
  simpa [x.hermitian, Complex.sq_norm, Complex.mul_conj] using congrArg Complex.re (x.square 1)


def projector (ρ : Representation ℂ G V) : End ℂ V := ∑ t, x.c t • ρ t

theorem projector_apply (ρ : Representation ℂ G V) (v : V) :
    x.projector ρ v = ∑ g, x.c g • ρ g v := by
  simp only [projector, LinearMap.sum_apply, LinearMap.smul_apply]

theorem projection [FiniteDimensional ℂ V] {ρ : Representation ℂ G V}
    (unitary : ∀ (g : G) (v w : V), ⟪ρ g v, ρ g w⟫_ℂ = ⟪v, w⟫_ℂ) :
    (x.projector ρ).IsSymmetricProjection := by
  constructor
  · change x.projector ρ * x.projector ρ = x.projector ρ
    ext v
    rw [mul_apply_eq_comp, projector_apply, projector_apply]
    simp only [map_sum, map_smul]
    simpa only [map_mul, mul_apply_eq_comp] using x.square_sum (fun t => ρ t v)
  · intro v w
    simp only [projector_apply, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right]
    refine Fintype.sum_equiv (Equiv.inv G) _ _ fun g => ?_
    rw [← LinearMap.adjoint_inner_right, New.adjoint_rep_of_unitary unitary]
    simp [x.hermitian]

-- Uniform mean over the conjugacy action, including repeated values.
def mean (ψ : G → ℂ) (s : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ a : G, ψ (a * s * a⁻¹)

theorem pair_mean (ψ : G → ℂ) : ∑ s, x.c s * ψ s = ∑ s, x.c s * mean ψ s := by
  have h (a : G) : ∑ s, x.c s * ψ (a * s * a⁻¹) = ∑ s, x.c s * ψ s := by
    refine Fintype.sum_equiv (MulAut.conj a) _ _ fun s => ?_
    rw [EquivLike.coe_coe, MulAut.conj_apply, x.central]
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ a : G, ∑ s, x.c s * ψ (a * s * a⁻¹) := by
      simp_rw [h]
      rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero)]
    _ = _ := by
      rw [sum_comm, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mean, mul_left_comm (x.c s), Finset.mul_sum (a := x.c s)]

theorem pair_bound {ψ : G → ℂ} {b : ℝ} (bp : 0 < b)
    (rare : (x.c 1).re ≤ (b ^ 8)⁻¹ / 2)
    (energy : ∑ s, ‖mean ψ s‖ ^ 2 ≤ 2) :
    ‖∑ s, x.c s * ψ s‖ ≤ (b ^ 4)⁻¹ := by
  rw [x.pair_mean]
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  calc
    _ ≤ (∑ s, ‖x.c s‖ * ‖mean ψ s‖) ^ 2 := by
      grw [norm_sum_le, norm_mul_le]
    _ ≤ (∑ s, ‖x.c s‖ ^ 2) * (∑ s, ‖mean ψ s‖ ^ 2) :=
      sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (b ^ 8)⁻¹ / 2 * 2 :=
      mul_le_mul (x.mass.le.trans rare) energy (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = ((b ^ 4)⁻¹) ^ 2 := by ring

end Coefficients
end Inequality.Isometry
end
