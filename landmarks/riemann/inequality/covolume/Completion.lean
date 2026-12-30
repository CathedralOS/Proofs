noncomputable section
namespace Inequality.Covolume
open New Matrix Real
open scoped ComplexOrder

variable {s t : ℕ} (W : System s t) {I : Type} [Fintype I] [DecidableEq I]

def gram (v : I → Vec t) : ℂ := (formGram W.matrix (W.lift ∘ v)).det

theorem nonzero (positive : W.matrix.PosDef) (injective : Function.Injective W.lift)
    {v : I → Vec t} (independent : LinearIndependent ℂ v) : gram W v ≠ 0 := by
  let C := (Matrix.of (W.lift ∘ v))ᵀ
  have hC : Function.Injective C.mulVec :=
    Matrix.mulVec_injective_iff.mpr (independent.map_injOn _ injective.injOn)
  have eq : formGram W.matrix (W.lift ∘ v) = Cᴴ * W.matrix * C := by
    rw [Matrix.mul_assoc]
    ext
    simp [formGram, C, Matrix.mul_apply, dotProduct, mulVec, Function.swap]
  rw [gram, eq]
  have pos := positive.conjTranspose_mul_mul_same hC
  exact pos.posSemidef.posDef_iff_det_ne_zero.mp pos

theorem gram_eq {n : ℕ} (y : Fin n → Vec t) (σ : ℂ ≃+* ℂ) :
    formGram W.matrix (W.coord σ ∘ y) = W.gram y σ := by
  unfold System.gram
  rw [Matrix.mul_assoc]
  ext
  simp [formGram, Matrix.mul_apply, dotProduct, mulVec, Function.swap]

-- An arbitrary automorphism need not commute with complex conjugation.
-- Use its conjugate on the left, then bound *both* principal determinants.
theorem conjugate (fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j)
    (v : I → Vec t) {h : ℝ}
    (bound : ∀ σ, ‖(formGram W.matrix (W.coord σ ∘ v)).det‖ ≤ exp h)
    (σ : ℂ ≃+* ℂ) : ‖σ (gram W v)‖ ≤ exp h := by
  let starC : ℂ ≃+* ℂ := starRingAut
  let τ : ℂ ≃+* ℂ := (starC.trans σ).trans starC
  let x := W.coord τ ∘ v
  let y := W.coord σ ∘ v
  have eq : σ (gram W v) = (Matrix.of fun i j => Star.star (x i) ⬝ᵥ W.matrix *ᵥ y j).det := by
    rw [gram, σ.map_det]
    apply congrArg Matrix.det
    ext i j
    simp [formGram, x, y, System.coord, τ, starC, dotProduct, mulVec, fixed]
  apply le_of_sq_le_sq _ (exp_nonneg h)
  rw [eq, sq (exp h)]
  exact (norm_det_pairing_sq_le W.positive x y).trans
    (mul_le_mul (bound τ) (bound σ) (norm_nonneg _) (exp_nonneg _))

theorem complete (fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j)
    {n m : ℕ} {y : Fin n → Vec t} {z : Fin m → Vec t} {c h : ℝ}
    (small : W.Covolume y c) (short : ∀ i σ, W.size (z i) σ ≤ exp h)
    (σ : ℂ ≃+* ℂ) : ‖σ (gram W (Sum.elim y z))‖ ≤ exp (c + m * h) := by
  apply conjugate W fixed _ _ σ
  intro τ
  rw [exp_add]
  refine (fischer_det_inequality (posSemidef_formGram W.positive _)).trans ?_
  have left := small τ
  have right := W.covolume z h short τ
  rw [← gram_eq] at left right
  exact mul_le_mul left right (norm_nonneg _) (exp_nonneg _)

end Inequality.Covolume
end
