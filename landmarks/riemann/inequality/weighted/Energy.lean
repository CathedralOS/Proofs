import Averaging

noncomputable section
namespace Inequality.Weighted
open New Module LinearMap Finset Complex
open scoped InnerProductSpace

variable {S T G : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    [Group G] [Fintype G] {ρ : Representation ℂ G T}

-- Apply Cauchy–Schwarz to a positive combination of two nested projections.
-- The cross term is exactly the smaller rank.
private theorem normTest (W V : Submodule ℂ T) (sub : W ≤ V) (k : ℝ) :
    ‖hilbertSchmidtVector (orthoProj W) +
      (k : ℂ) • hilbertSchmidtVector (orthoProj V)‖ ^ 2 =
      (2 * k + 1) * finrank ℂ W + k ^ 2 * finrank ℂ V := by
  have nested : orthoProj V ∘ₗ orthoProj W = orthoProj W :=
    LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr (sub (W.starProjection_apply_mem x))
  have cross := hilbertSchmidtNorm_orthoProj_comp_sq V (orthoProj W)
  rw [nested, hilbertSchmidtNorm_orthoProj_sq, adjoint_orthoProj, orthoProj_comp_self,
    ← inner_conj_symm, conj_re] at cross
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, mul_pow, norm_real, Real.norm_eq_abs, sq_abs,
    inner_smul_right]
  have hilbertSchmidtNorm_def (A : T →ₗ[ℂ] T) : hilbertSchmidtNorm A = ‖hilbertSchmidtVector A‖ := rfl
  simp only [RCLike.re_to_complex, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, ← cross, ← hilbertSchmidtNorm_def,
    hilbertSchmidtNorm_orthoProj_sq]
  ring

def energy (ρ : Representation ℂ G T) (B : S →ₗ[ℂ] T) (W : Submodule ℂ T) :=
  ∑ g : G, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ g ∘ₗ B) ^ 2

theorem joint (unitary : ∀ (g : G) (x y : T), ⟪ρ g x, ρ g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (B : S →ₗ[ℂ] T) (W V : Submodule ℂ T) (sub : W ≤ V) (k : ℝ) (hk : 0 ≤ k) :
    (energy ρ B W + k * energy ρ B V) ^ 2 ≤
      ((2 * k + 1) * finrank ℂ W + k ^ 2 * finrank ℂ V) *
        (Fintype.card G * ∑ g : G, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2) := by
  let total := ∑ g : G, hilbertSchmidtVector ((ρ g ∘ₗ B) ∘ₗ (ρ g ∘ₗ B).adjoint)
  let test := hilbertSchmidtVector (orthoProj W) + (k : ℂ) • hilbertSchmidtVector (orthoProj V)
  have normTotal : ‖total‖ ^ 2 = Fintype.card G * ∑ g : G,
      hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2 := by
    unfold total
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_sum_sum_eq_card_mul
      (fun g ↦ ((hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2 : ℝ) : ℂ))
        (inner_hilbertSchmidtVector_translate unitary B),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  have projected (U : Submodule ℂ T) :
      energy ρ B U = re ⟪hilbertSchmidtVector (orthoProj U), total⟫_ℂ := by
    simp only [energy, total, hilbertSchmidtNorm_orthoProj_comp_sq, inner_sum, re_sum]
  have price : energy ρ B W + k * energy ρ B V = re ⟪test, total⟫_ℂ := by
    simp only [test, inner_add_left, inner_smul_left, conj_ofReal, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, projected]
  have bound := price.le.trans ((re_le_norm _).trans (norm_inner_le_norm _ _))
  refine (pow_le_pow_left₀ (by unfold energy; positivity) bound 2).trans_eq ?_
  rw [mul_pow, normTotal, show ‖test‖ ^ 2 = _ from normTest W V sub k]

-- The tangent at full coverage leaves only one millionth of the full
-- deficit. Large weights are affordable because the moment error is tiny.
theorem tangent {x y p α ε : ℝ} (hp : 0 < p) (ha : α ≤ 1) (he : 0 ≤ ε)
    (total : (1 - ε) * p ≤ y)
    (cs : (x + 499999 * y) ^ 2 ≤
      (499999 ^ 2 + 999999 * α) * ((1 + ε) * p ^ 2)) :
    x ≤ ((1 + 999999 * α) / 1000000 + 749999 * ε) * p := by
  apply le_of_mul_le_mul_right _ hp
  linarith only [cs, sq_nonneg (x + 499999 * y - 500000 * p),
    mul_le_mul_of_nonneg_right total hp.le,
    mul_le_mul_of_nonneg_right ha (show 0 ≤ ε * p ^ 2 by positivity)]

end Inequality.Weighted
end
