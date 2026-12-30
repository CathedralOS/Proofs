import TensorMaps
import RowCoordinates
import SourceAction
import WeightChecks

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New Quadratic.Level Quadratic.Level.Finite Definite Module Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

abbrev WordsAt (τ : Label D) := Word (width D) (degree D τ)
abbrev SymbolsAt (τ : Label D) := Sym (Fin (width D)) (degree D τ)

def localFilling (τ : Label D) : Matrix (WordsAt D τ) (SymbolsAt D τ) ℂ :=
  filling (width_gt_one D hl) (single_row D τ)

def localMinors (g : (standard D).rational) (τ : Label D) :
    Matrix (WordsAt D τ) (WordsAt D τ) ℂ :=
  minors (width_gt_one D hl) (single_row D τ)
    (Coefficients.atEmbedding D ((starRingEnd ℂ).comp (complexAt D τ)) g)

def localSchur (g : (standard D).rational) (τ : Label D) :
    Matrix (SymbolsAt D τ) (SymbolsAt D τ) ℂ :=
  rescale label (factor D τ g).val

def fiberSize (τ : Label D) (s : SymbolsAt D τ) : ℂ :=
  ((Finset.univ.filter fun x => label x = s).card : ℂ)

theorem local_gram (τ : Label D) :
    (localFilling D hl τ)ᴴ * localFilling D hl τ = diagonal (fiberSize D τ) :=
  gram_eq (width_gt_one D hl) (single_row D τ)

theorem local_stable (g : (standard D).rational) (τ : Label D) :
    localMinors D hl g τ * localFilling D hl τ = localFilling D hl τ * localSchur D g τ :=
  (schur_iff (width_gt_one D hl) (single_row D τ)
    (Coefficients.atEmbedding D ((starRingEnd ℂ).comp (complexAt D τ)) g) _).mpr rfl

def sourceFilling := box (localFilling D hl)
def sourceMinors (g : (standard D).rational) := box (localMinors D hl g)
def sourceSchur (g : (standard D).rational) := box (localSchur D g)

theorem source_gram :
    (sourceFilling D hl)ᴴ * sourceFilling D hl =
      diagonal (fun s => ∏ τ, fiberSize D τ (s τ)) := by
  rw [sourceFilling, ← box_adjoint, ← box_mul, ← box_diagonal (fiberSize D)]
  exact congrArg box (funext (local_gram D hl))

theorem source_stable (g : (standard D).rational) :
    sourceMinors D hl g * sourceFilling D hl = sourceFilling D hl * sourceSchur D g := by
  rw [sourceMinors, sourceFilling, sourceSchur, ← box_mul, ← box_mul]
  exact congrArg box (funext (local_stable D hl g))

end Inequality.Ramification.Symmetric
end
