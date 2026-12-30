import HeckeSystem

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

/-- Integer coefficient rows, including the case of a block for each class.
    Only the columns must be independent. -/
structure Rows (k : ℕ) where
  n : ℕ
  coeff : Matrix (Fin n) (Fin k) ℤ
  separate : Function.Injective (coeff.map (Int.cast : ℤ → ℂ)).mulVec

namespace Rows
variable (r : Rows k)

def gram (R : Type) [Ring R] : Matrix (Fin k) (Fin k) R :=
  (r.coeffᵀ * r.coeff).map Int.cast

theorem positive : (r.gram ℂ).PosDef := by
  let A := r.coeff.map (Int.cast : ℤ → ℂ)
  have eq : r.gram ℂ = Aᴴ * A := by
    ext i j
    simp [gram, A, Matrix.mul_apply]
  rw [eq]
  exact PosDef.conjTranspose_mul_self A r.separate

theorem fixed (σ : ℂ ≃+* ℂ) (i j : Fin k) : σ (r.gram ℂ i j) = r.gram ℂ i j :=
  map_intCast σ _

theorem map_gram {R : Type} [Ring R] (e : ℂ →+* R) :
    (r.gram ℂ).map e = r.gram R := by
  ext
  exact map_intCast e _

end Rows

/-- Evaluate the twisted lift in coordinates and pull the uniform class
    metric back to its common source. -/
structure Evaluation (k t : ℕ) where
  rows : Rows k
  lift : Matrix (Fin k) (Fin t) ℂ
  separate : Function.Injective lift.mulVec

namespace Evaluation
variable (u : Evaluation k t)

def form : Matrix (Fin t) (Fin t) ℂ :=
  u.liftᴴ * u.rows.gram ℂ * u.lift

theorem positive : u.form.PosDef :=
  u.rows.positive.conjTranspose_mul_mul_same u.separate

theorem pairing (x y : Vec t) :
    Star.star x ⬝ᵥ u.form *ᵥ y =
    Star.star (u.lift *ᵥ x) ⬝ᵥ u.rows.gram ℂ *ᵥ (u.lift *ᵥ y) := by
  rw [form, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]

end Evaluation

end Inequality.Adic.Metrics
end
