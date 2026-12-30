import TensorAction

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {I : Type} [Fintype I] {X Y Z : I → Type}

/-- Tensor product of rectangular maps with dependent index sets. -/
def box (A : ∀ i, Matrix (X i) (Y i) ℂ) :
    Matrix (∀ i, X i) (∀ i, Y i) ℂ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

theorem box_mul [DecidableEq I] [∀ i, Fintype (Y i)]
    (A : ∀ i, Matrix (X i) (Y i) ℂ) (B : ∀ i, Matrix (Y i) (Z i) ℂ) :
    box (fun i => A i * B i) = box A * box B := by
  ext x y
  simp only [box, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem box_adjoint (A : ∀ i, Matrix (X i) (Y i) ℂ) :
    box (fun i => (A i)ᴴ) = (box A)ᴴ := by
  ext x y
  simp [box, star_prod]

theorem box_diagonal [∀ i, DecidableEq (X i)] (d : ∀ i, X i → ℂ) :
    box (fun i => diagonal (d i)) = diagonal (fun x => ∏ i, d i (x i)) := by
  ext x y
  by_cases h : x = y
  · subst y
    simp [box]
  obtain ⟨i, ne⟩ := Function.ne_iff.mp h
  rw [Matrix.diagonal_apply_ne _ h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ ne)

variable {M N : Type} [Fintype M] [Fintype N] [DecidableEq M]

theorem gram_invariance (F : Matrix M N ℂ) (T : unitaryGroup M ℂ) (S : Matrix N N ℂ)
    (stable : T.val * F = F * S) :
    Sᴴ * (Fᴴ * F) * S = Fᴴ * F := by
  have eq : Sᴴ * (Fᴴ * F) * S = (F * S)ᴴ * (F * S) := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have inv : T.valᴴ * T.val = 1 := T.property.1
  rw [eq, ← stable, conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc T.valᴴ, inv, Matrix.one_mul]

end Inequality.Ramification.Symmetric
end
