import SourceMinors
import PurePowers

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New Quadratic.Level Quadratic.Level.Finite Definite Module Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def sourceSize (s : BasisIndex D) : ℂ := ∏ τ, fiberSize D τ (s τ)
def sourceScale (s : BasisIndex D) : ℂ := ∏ τ, scale label (s τ)

theorem size_ne (s : BasisIndex D) : sourceSize D s ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro τ _
  rw [fiberSize, ← scale_sq]
  exact pow_ne_zero _ (nonzero label onto _)

theorem scale_squared (s : BasisIndex D) : sourceScale D s ^ 2 = sourceSize D s := by
  simp only [sourceScale, sourceSize, ← Finset.prod_pow, scale_sq, fiberSize]

variable (g : (standard D).rational)

theorem source_unique (B : Matrix (BasisIndex D) (BasisIndex D) ℂ) :
    sourceMinors D hl g * sourceFilling D hl = sourceFilling D hl * B ↔
      B = sourceSchur D g := by
  refine ⟨fun h => ?_, fun eq => eq.symm ▸ source_stable D hl g⟩
  have eq := congrArg ((sourceFilling D hl)ᴴ * ·) (h.symm.trans (source_stable D hl g))
  simp only [← Matrix.mul_assoc, source_gram] at eq
  ext s t
  have entry := congrArg (fun A : Matrix (BasisIndex D) (BasisIndex D) ℂ => A s t) eq
  simp only [Matrix.diagonal_mul] at entry
  exact mul_left_cancel₀ (size_ne D s) entry

theorem coordinates (s t : BasisIndex D) :
    sourceSchur D g s t = (sourceScale D s)⁻¹ *
      ((productAction (factor D) g).val s t * sourceScale D t) := by
  change (∏ τ, localSchur D g τ (s τ) (t τ)) =
    (sourceScale D s)⁻¹ * ((∏ τ, (factor D τ g).val (s τ) (t τ)) * sourceScale D t)
  simp only [localSchur, rescale, Matrix.of_apply, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib, sourceScale]

def tensorRep (τ : Label D) :=
  (repeated (degree D τ)).comp
    (Coefficients.atEmbedding D ((starRingEnd ℂ).comp (complexAt D τ)))

theorem tensor_rep_eq (g : (standard D).rational) :
    (productAction (tensorRep D) g).val = sourceMinors D hl g := by
  change box (fun τ => (tensorRep D τ g).val) = _
  exact congrArg box (funext fun τ =>
    (minors_eq (width_gt_one D hl) (single_row D τ)
      (Coefficients.atEmbedding D ((starRingEnd ℂ).comp (complexAt D τ)) g)).symm)

include hl in
theorem source_isometry :
    (sourceSchur D g)ᴴ * diagonal (sourceSize D) * sourceSchur D g =
      diagonal (sourceSize D) := by
  have stable := source_stable D hl g
  rw [← tensor_rep_eq] at stable
  have eq := gram_invariance _ _ _ stable
  rw [source_gram] at eq
  exact eq

theorem mixed_gram_ne_one :
    (indicator (label (k := 2) (a := 2)))ᴴ * indicator (label (k := 2) (a := 2)) ≠ 1 := by
  rw [raw_gram _ onto]
  intro eq
  have h := congrArg (fun A : Matrix (Sym (Fin 2) 2) (Sym (Fin 2) 2) ℂ =>
    A (label id) (label id)) eq
  rw [diagonal_apply_eq, Matrix.one_apply_eq, mixed_size] at h
  norm_num at h

end Inequality.Ramification.Symmetric
end
