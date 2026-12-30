noncomputable section
namespace Inequality.Covolume
open Matrix New Finset

variable {s t n m : ℕ} {I : Type} [Fintype I] [DecidableEq I]

-- Apply two different changes of rows to the two arguments of a pairing.
theorem integral_det (O : Subring ℂ) (G : Matrix (Fin t) (Fin t) ℂ)
    (x : I → Vec t) (A B : Matrix I I ℂ)
    (entries : ∀ i j, Star.star ((A * Matrix.of x) i) ⬝ᵥ G *ᵥ (B * Matrix.of x) j ∈ O) :
    Star.star A.det * (formGram G x).det * B.det ∈ O := by
  let X := (Matrix.of x)ᵀ
  have base : formGram G x = Xᴴ * G * X := by
    rw [Matrix.mul_assoc]
    ext
    simp [formGram, X, Matrix.mul_apply, dotProduct, mulVec, Function.swap]
  have pair (U V : Matrix I (Fin t) ℂ) :
      Uᵀᴴ * G * Vᵀ = Matrix.of fun i j => Star.star (U i) ⬝ᵥ G *ᵥ V j := by
    rw [Matrix.mul_assoc]
    ext
    simp [Matrix.mul_apply, dotProduct, mulVec]
  have h : (((A * Matrix.of x)ᵀᴴ * G * (B * Matrix.of x)ᵀ).det) ∈ O := by
    rw [pair, det_apply']
    refine sum_mem fun σ _ => mul_mem (intCast_mem _ _) (prod_mem fun i _ => ?_)
    exact entries (σ i) i
  have eq : (A * Matrix.of x)ᵀᴴ * G * (B * Matrix.of x)ᵀ =
      Aᵀᴴ * formGram G x * Bᵀ := by
    simp only [base, X, transpose_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [eq, det_mul, det_mul, det_conjTranspose, det_transpose, det_transpose] at h
  exact h

def extendRows {R : Type} [CommRing R] [Algebra R ℂ]
    (u : Matrix (Fin n) (Fin n) R) (γ : ℂ) (m : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ :=
  fromBlocks (u.map (algebraMap R ℂ)) 0 0 (diagonal fun _ => γ)

theorem extended_det {R : Type} [CommRing R] [Algebra R ℂ]
    (u : Matrix (Fin n) (Fin n) R) (γ : ℂ) (m : ℕ) :
    (extendRows u γ m).det = algebraMap R ℂ u.det * γ ^ m := by
  rw [extendRows, det_fromBlocks_zero₂₁, RingHom.map_det, det_diagonal, Fin.prod_const]
  rfl

theorem extended_mem {R : Type} [CommRing R] [Algebra R ℂ]
    (u : Matrix (Fin n) (Fin n) R) (γ : ℂ)
    (y : Fin n → Vec t) (z : Fin m → Vec t) (S : Set (Vec t))
    (hy : ∀ i, (∑ j, algebraMap R ℂ (u i j) • y j) ∈ S)
    (hz : ∀ j, γ • z j ∈ S) :
    ∀ i, (extendRows u γ m * Matrix.of (Sum.elim y z)) i ∈ S := by
  rintro (i | i)
  · convert hy i using 1
    ext
    simp [extendRows, Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, Algebra.smul_def]
  · convert hz i using 1
    ext
    simp [extendRows, Matrix.mul_apply, Fintype.sum_sum_type, diagonal_apply]

end Inequality.Covolume
end
