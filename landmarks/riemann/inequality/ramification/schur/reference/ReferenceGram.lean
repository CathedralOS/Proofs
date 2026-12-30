import HeightTwo
import Lean.Util.CollectAxioms

noncomputable section
open Matrix Finset New «GL» MvPolynomial
namespace Reference
variable {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {n : Φ → Type} [∀ τ, Fintype (n τ)] [∀ τ, DecidableEq (n τ)]
    {κ : Φ → ℕ → ℕ}

open scoped Classical ComplexOrder

def multiplicity (i : WeylIndexFamily n κ) : ℕ :=
  (univ.filter fun T : ColumnFilling n κ => fillingPoly ℂ T = nablaBasis ℂ n κ i).card

variable (row : ∀ τ, ∀ h < rankAt n τ, h ≠ 1 → κ τ h = 0)
include row

theorem gram :
    (weylGramOver : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) =
      diagonal (fun i => (multiplicity i : ℂ)) := by
  rw [weylGramOver_eq_transpose_mul]
  ext i j
  rw [Matrix.mul_apply]
  by_cases h : i = j
  · subst j
    rw [diagonal_apply_eq]
    have term (T : ColumnFilling n κ) :
        (fillingMatrixOver ℂ n κ)ᵀ i T * fillingMatrixOver ℂ n κ T i =
          if fillingPoly ℂ T = nablaBasis ℂ n κ i then 1 else 0 := by
      rw [Matrix.transpose_apply, entry row]; split <;> simp
    simp only [term, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, multiplicity]
  · rw [diagonal_apply_ne _ h]
    apply sum_eq_zero
    intro T _
    rw [Matrix.transpose_apply, entry row, entry row]
    by_cases eq : fillingPoly ℂ T = nablaBasis ℂ n κ i
    · simp [eq, basis_injective.ne h]
    · simp [eq]

theorem schur_unique (z : ∀ τ, Matrix (n τ) (n τ) ℂ)
    (B : Matrix (WeylIndexFamily n κ) (WeylIndexFamily n κ) ℂ) :
    minorsMatrix κ z * fillingMatrixOver ℂ n κ = fillingMatrixOver ℂ n κ * B ↔
      B = schur κ z := by
  rw [← fillingMatrixOver_mul_schur]
  refine ⟨fun h => ?_, fun eq => by rw [eq]⟩
  have eq := congrArg ((fillingMatrixOver ℂ n κ)ᵀ * ·) h.symm
  simp only [← Matrix.mul_assoc, ← weylGramOver_eq_transpose_mul, gram row] at eq
  have pos : (diagonal (fun i : WeylIndexFamily n κ => (multiplicity i : ℂ))).PosDef :=
    gram row ▸ weylGramOver_posDef
  exact pos.isUnit.mul_right_inj.mp eq

open Lean in
run_cmd do
  for name in [``entry, ``gram, ``schur_unique, ``two_rows] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
    logInfo m!"{name} uses {axioms}"

end Reference
end
