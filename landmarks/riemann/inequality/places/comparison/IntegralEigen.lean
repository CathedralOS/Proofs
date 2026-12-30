import SingleLift
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

noncomputable section
namespace Inequality.Adic.Comparison
open Module Real

-- A finite family of coefficients detects integrality at v. The coordinates
-- need not be a basis. They only have to separate vectors.
structure Coordinates (n : ℕ) where
  size : ℕ
  read : Vec n →ₗ[ℂ] Vec size
  separate : Function.Injective read

variable {n t : ℕ}

def Coordinates.integral (c : Coordinates n) (v : Place) (z : Vec n) : Prop :=
  ∀ i, value v (c.read z i) ≤ 1

-- Rescaling by a largest coefficient puts the vector in the integral set
-- with a coordinate equal to one, even for a nondiscrete valuation.
theorem Coordinates.primitive (c : Coordinates n) (v : Place) {z : Vec n} (hz : z ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ c.integral v (a • z) ∧
      ∀ μ : ℂ, c.integral v (μ • a • z) → value v μ ≤ 1 := by
  have exists_ne : ∃ i, c.read z i ≠ 0 := by
    by_contra! h
    exact hz (c.separate (by rw [map_zero]; exact funext h))
  obtain ⟨j, hj⟩ := exists_ne
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun k => value v (c.read z k)) ⟨j, Finset.mem_univ _⟩
  have pos : 0 < value v (c.read z j) :=
    norm_pos_iff.mpr ((map_ne_zero_iff v.iso v.iso.injective).mpr hj)
  have bound := pos.trans_le (hmax j (Finset.mem_univ _))
  have hi : c.read z i ≠ 0 := fun h => by simp [h] at bound
  refine ⟨(c.read z i)⁻¹, inv_ne_zero hi, fun k => ?_, fun μ h => ?_⟩
  · rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, inv_mul_le_iff₀ bound,
      mul_one]
    exact hmax k (Finset.mem_univ _)
  · simpa only [map_smul, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hi, mul_one] using h i

theorem detBound (N : ℂ →* ℝ) (pos : ∀ z, 0 ≤ N z) (u : End ℂ (Vec t)) {B : ℝ}
    (eigen : ∀ α z, u.HasEigenvector α z → N α ≤ B) : N u.det ≤ B ^ t := by
  have dim : t = finrank ℂ (Vec t) := by simp [Vec]
  conv_rhs => rw [dim, ← u.charpoly_natDegree, ← IsAlgClosed.card_roots_eq_natDegree]
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _), map_multiset_prod]
  refine Multiset.prod_map_le_pow_card (fun α _ => pos α) fun α h => ?_
  obtain ⟨z, hz⟩ := ((End.hasEigenvalue_iff_isRoot_charpoly u α).mpr
    (Polynomial.isRoot_of_mem_roots h)).exists_hasEigenvector
  exact eigen α z hz

theorem integralDet (v : Place) (c : Coordinates n) (lift : Vec t →ₗ[ℂ] Vec n)
    (injective : Function.Injective lift) (u : End ℂ (Vec t))
    (preserve : ∀ z, c.integral v (lift z) → c.integral v (lift (u z))) :
    value v u.det ≤ 1 := by
  have h : value v u.det ≤ (1 : ℝ) ^ t := by
    refine detBound (value v).toMonoidHom (nonneg v) u fun α z hz => ?_
    have nz : lift z ≠ 0 := fun h0 => hz.2 (injective (h0.trans (map_zero lift).symm))
    obtain ⟨a, _, inside, maximal⟩ := c.primitive v nz
    apply maximal α
    rw [← map_smul] at inside
    have kept := preserve (a • z) inside
    rwa [map_smul u, hz.apply_eq_smul, smul_comm a α, map_smul, map_smul] at kept
  simpa using h

end Inequality.Adic.Comparison
end
