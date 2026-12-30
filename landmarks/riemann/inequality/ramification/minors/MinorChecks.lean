import WeightedBound

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Matrix Finset

variable (v : Adic.Place)

private def probes (i : Fin 2) : Vec 2 :=
  (prime v : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) i

-- Both columns separately cost one power. They cannot share it.
theorem one_short : ¬ Fits v (prime v) 1 (probes v) := by
  intro fits
  have bound := necessary v zero_le_one fits Sum.inr
  have selected : select (augment (probes v)) Sum.inr =
      (prime v : ℂ)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    change probes v j i = _
    simp [probes, Matrix.one_apply, eq_comm]
  have large : 1 < (prime v : ℝ) := by exact_mod_cast v.below.property.one_lt
  have pos : 0 < (prime v : ℝ) := one_pos.trans large
  rw [selected, det_smul, det_one, mul_one, Fintype.card_fin, map_mul, map_pow, map_inv₀,
    Subring.coe_natCast, here, inv_inv, pow_two, ← mul_assoc,
    inv_mul_cancel₀ pos.ne', one_mul] at bound
  exact large.not_ge (bound.trans_eq (prod_eq_one fun _ _ => rfl))

theorem two_succeed : Fits v ((prime v : integers v) ^ 2) 1 (probes v) := by
  let A := (prime v : integers v) • (1 : Matrix (Fin 2) (Fin 2) (integers v))
  refine ⟨A, by simp [A], fun j i => ?_⟩
  have eq : lift v A = (prime v : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    simp [lift, A, Matrix.one_apply, apply_ite (Subtype.val : integers v → ℂ)]
  have ne : (prime v : ℂ) ≠ 0 := by exact_mod_cast v.below.property.ne_zero
  rw [eq, probes, smul_mulVec, one_mulVec, smul_inv_smul₀ ne]
  by_cases e : j = i <;> simp [Matrix.one_apply, e]

end Inequality.Divisibility.Minors
end
