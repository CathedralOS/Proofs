noncomputable section
namespace Inequality.Covolume
open Matrix New

variable {s t : ℕ} {I : Type} [Fintype I] [DecidableEq I]

def metric (W : System s t) : Matrix (Fin t) (Fin t) ℂ :=
  let B := LinearMap.toMatrix' W.lift
  Bᴴ * W.matrix * B

theorem pulled (W : System s t) (v : I → Vec t) :
    gram W v = (formGram (metric W) v).det := by
  let B := LinearMap.toMatrix' W.lift
  have columns : (Matrix.of (W.lift ∘ v))ᵀ = B * (Matrix.of v)ᵀ := by
    ext i j
    exact (congrFun (LinearMap.toMatrix'_mulVec W.lift (v j)) i).symm
  have coord {k : ℕ} (G : Matrix (Fin k) (Fin k) ℂ) (x : I → Vec k) :
      formGram G x = (Matrix.of x)ᵀᴴ * G * (Matrix.of x)ᵀ := by
    rw [Matrix.mul_assoc]
    ext
    simp [formGram, Matrix.mul_apply, dotProduct, mulVec, Function.swap]
  rw [gram, coord, coord, columns]
  simp only [metric, B, conjTranspose_mul, Matrix.mul_assoc]

theorem volume_change (W : System s t) (v : I → Vec t) (card : Fintype.card I = t)
    (G : Matrix (Fin t) (Fin t) ℂ) (ne : G.det ≠ 0) :
    (formGram G v).det * ((metric W).det / G.det) = gram W v := by
  let e := (Fintype.equivFinOfCardEq card).symm
  let C := (Matrix.of (v ∘ e))ᵀ
  have scale (H : Matrix (Fin t) (Fin t) ℂ) :
      (formGram H v).det = Cᴴ.det * H.det * C.det := by
    rw [← det_submatrix_equiv_self e, ← det_mul, ← det_mul]
    apply congrArg Matrix.det
    rw [Matrix.mul_assoc]
    ext
    simp [formGram, C, Matrix.mul_apply, dotProduct, mulVec, Function.swap]
  rw [pulled, scale, scale]
  field_simp

end Inequality.Covolume
end
