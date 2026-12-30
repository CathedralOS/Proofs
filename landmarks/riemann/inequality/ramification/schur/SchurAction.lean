import SourceGram

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New Quadratic.Level Quadratic.Level.Finite Definite Module Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl

theorem schur_one : sourceSchur D 1 = 1 := by
  symm
  apply (source_unique D hl 1 _).mp
  rw [← tensor_rep_eq, map_one, Matrix.mul_one]
  exact Matrix.one_mul _

theorem schur_mul (g h : (standard D).rational) :
    sourceSchur D (g * h) = sourceSchur D g * sourceSchur D h := by
  symm
  apply (source_unique D hl (g * h) _).mp
  have law := Transported.intertwine
    (Matrix (∀ τ, WordsAt D τ) (∀ τ, WordsAt D τ) ℂ)
    (Matrix (BasisIndex D) (BasisIndex D) ℂ)
    (Matrix (∀ τ, WordsAt D τ) (BasisIndex D) ℂ) (· * ·) (· * ·) (· * ·) (· * ·) Eq
    (fun _ _ _ => Eq.trans) (fun b _ _ => congrArg (b * ·)) (fun b _ _ => congrArg (· * b))
    Matrix.mul_assoc (fun b l y => (Matrix.mul_assoc b l y).symm) Matrix.mul_assoc
    _ _ _ _ _ (source_stable D hl g) (source_stable D hl h)
  rw [← tensor_rep_eq, map_mul]
  rw [← tensor_rep_eq, ← tensor_rep_eq] at law
  exact law

def schurAction :
    (standard D).rational →* Matrix (BasisIndex D) (BasisIndex D) ℂ where
  toFun := sourceSchur D
  map_one' := schur_one D hl
  map_mul' := schur_mul D hl

end Inequality.Ramification.Symmetric
end
