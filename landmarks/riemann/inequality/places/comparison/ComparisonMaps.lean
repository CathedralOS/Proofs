import IntegralEigen

noncomputable section
namespace Inequality.Adic.Comparison
open Module Real

-- Use coordinates on the common source and on each (possibly different)
-- ambient form space. The projection is written in source coordinates.
structure Lift (t : ℕ) where
  n : ℕ
  lift : Vec t →ₗ[ℂ] Vec n
  injective : Function.Injective lift
  test : Vec n →ₗ[ℂ] Vec t
  project : Vec n →ₗ[ℂ] Vec t
  projected : ∀ y, test (lift (project y)) = test y
  compare : End ℂ (Vec n)
  good : Set (Vec n)
  admissible : ∀ z, compare (lift z) ∈ good

namespace Lift
variable {t : ℕ} (u : Lift t)

def gram : End ℂ (Vec t) := u.test.comp u.lift
def compress : End ℂ (Vec t) := u.project.comp (u.compare.comp u.lift)
def pairing : End ℂ (Vec t) := u.test.comp (u.compare.comp u.lift)

theorem determinant : u.gram.det * u.compress.det = u.pairing.det := by
  rw [← LinearMap.det_comp]
  exact congrArg LinearMap.det (LinearMap.ext fun z => u.projected (u.compare (u.lift z)))

-- A clearing operator need only work on the good part of the integral
-- ambient vectors. Its determinant measures the cost of projection.
structure Clearing (v : Place) (cost : ℝ) where
  coords : Coordinates u.n
  keep : ∀ y, coords.integral v y → coords.integral v (u.compare y)
  clear : End ℂ (Vec t)
  lower : exp (-(t * cost)) ≤ value v clear.det
  preserve : ∀ y ∈ u.good, coords.integral v y →
    coords.integral v (u.lift (clear (u.project y)))

theorem finite {v : Place} {cost : ℝ} (c : u.Clearing v cost) :
    value v u.compress.det ≤ exp (t * cost) := by
  have h := integralDet v c.coords u.lift u.injective (c.clear * u.compress)
    (fun z hz => c.preserve _ (u.admissible z) (c.keep _ hz))
  rw [map_mul, map_mul] at h
  have bound := (mul_le_mul_of_nonneg_right c.lower (nonneg v _)).trans h
  rwa [Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one] at bound

-- Quadratic energies may depend on the embedding. The projection need
-- only decrease energy on the same good subspace as at finite places.
structure Energy (σ : ℂ ≃+* ℂ) (cost : ℝ) where
  sq : Vec u.n → ℝ
  positive : ∀ z, z ≠ 0 → 0 < sq (u.lift z)
  scale : ∀ α z, sq (α • u.lift z) = ‖σ α‖ ^ 2 * sq (u.lift z)
  contract : ∀ y ∈ u.good, sq (u.lift (u.project y)) ≤ sq y
  short : ∀ z, sq (u.compare (u.lift z)) ≤ exp cost ^ 2 * sq (u.lift z)

theorem infinite {σ : ℂ ≃+* ℂ} {cost : ℝ} (c : u.Energy σ cost) :
    ‖σ u.compress.det‖ ≤ exp (t * cost) := by
  rw [exp_nat_mul]
  let N := (normHom (α := ℂ)).toMonoidHom.comp σ.toMonoidHom
  refine detBound N (fun z => norm_nonneg (σ z)) u.compress fun α z hz => ?_
  have h : c.sq (u.lift (u.compress z)) ≤ exp cost ^ 2 * c.sq (u.lift z) :=
    (c.contract _ (u.admissible z)).trans (c.short z)
  rw [hz.apply_eq_smul, map_smul, c.scale] at h
  exact le_of_sq_le_sq (le_of_mul_le_mul_right h (c.positive z hz.2)) (exp_pos _).le

end Lift
end Inequality.Adic.Comparison
end
