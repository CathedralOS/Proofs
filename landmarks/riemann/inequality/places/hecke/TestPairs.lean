import HeightCost
import Recover

noncomputable section
namespace Inequality.Adic.Hecke
open Finset Real Ratios Submodule

variable {t : ℕ} {f : Family t} {a : Pairing f} {ratio : Place → ℂ}
  {x B J S : ℝ}

theorem recover {p r : ℂ} (n : ℂ) (hp : p ≠ 0) (hr : r ≠ 0) :
    p / n * (r⁻¹ ^ 2 * (r ^ 2 / p)) = n⁻¹ := by
  rw [div_eq_mul_inv, div_eq_mul_inv, inv_pow]
  exact Transported.recover_norm ℂ (· * ·) Inv.inv 1 Eq (· ≠ 0)
    (fun _ _ _ => Eq.trans) (fun a _ _ => congrArg (a * ·))
    (fun _ _ c => congrArg (· * c)) (fun a b c => (mul_assoc a b c).symm)
    (fun a b c => by ring) (fun _ => inv_mul_cancel₀) one_mul p n⁻¹ (r ^ 2) hp (pow_ne_zero 2 hr)

-- The twisted lift spans a line in a complex inner product space.
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def projected (φ u w : E) : ℂ :=
  inner ℂ ((ℂ ∙ φ).starProjection u) ((ℂ ∙ φ).starProjection w)

theorem projected_eq (φ u w : E) :
    projected φ u w = inner ℂ u φ * inner ℂ φ w / (‖φ‖ : ℂ) ^ 2 := by
  rw [projected, inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr
    (starProjection_apply_mem ..), starProjection_singleton, inner_smul_right]
  simp [field]

-- The two tests use the same twist. Only the place is conjugated.
theorem testProduct (v : Place) {φ u w : E} {c r : ℂ} {l : ℝ} (real : Star.star r = r)
    (first : value v (c * r) * exp (-l) ≤ value v (inner ℂ u φ))
    (second : value (conjugate v) (c * r) * exp (-l) ≤ value (conjugate v) (inner ℂ w φ)) :
    value v (c * Star.star c * r ^ 2) * exp (-(l + l)) ≤
      value v (inner ℂ u φ * inner ℂ φ w) := by
  rw [← star_value, ← star_value, star_mul, real, mul_comm r, Complex.star_def,
    inner_conj_symm] at second
  rw [show c * Star.star c * r ^ 2 = c * r * (Star.star c * r) by ring,
    map_mul, neg_add, exp_add, mul_mul_mul_comm, map_mul (value v) (inner ℂ u φ)]
  exact mul_le_mul first second (mul_nonneg (nonneg _ _) (exp_pos _).le) (nonneg _ _)

end Inequality.Adic.Hecke
end
