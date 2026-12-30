import ReferenceGram

noncomputable section
open Matrix Finset New «GL» MvPolynomial
namespace Reference
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    {κ : Φ → ℕ → ℕ}

/-- The integral splitting works in every shape. -/
theorem by_splitting (z : ∀ τ, Matrix (n τ) (n τ) ℂ)
    (B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) :
    minorsMatrix κ z * fillingMatrixOver ℂ n κ = fillingMatrixOver ℂ n κ * B ↔
      B = schur κ z := by
  rw [← fillingMatrixOver_mul_schur]
  refine ⟨fun h => ?_, fun eq => by rw [eq]⟩
  obtain ⟨Q, left⟩ := exists_fillingMatrix_leftInverse (n := n) (κ := κ)
  have inverse : Q.map (Int.cast : ℤ → ℂ) * fillingMatrixOver ℂ n κ = 1 :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm.trans (by simp [left])
  have eq := congrArg (Q.map (Int.cast : ℤ → ℂ) * ·) h.symm
  simpa only [← Matrix.mul_assoc, inverse, Matrix.one_mul] using eq

/-- Retain the row condition in the measured statement. -/
theorem same_shape (_row : ∀ τ, ∀ h < rankAt n τ, h ≠ 1 → κ τ h = 0)
    (z : ∀ τ, Matrix (n τ) (n τ) ℂ)
    (B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) :
    minorsMatrix κ z * fillingMatrixOver ℂ n κ = fillingMatrixOver ℂ n κ * B ↔
      B = schur κ z :=
  by_splitting z B

open Lean in
run_cmd do
  let axs ← collectAxioms ``same_shape
  unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
    throwError "Unexpected axioms in splitting proof: {axs}"

end Reference
end
