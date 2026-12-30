import OrbitGram
import RowMinors
import RowBasis

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open Weights.SingleRow

variable {N : ℕ} {k : ℕ → ℕ} (rank : 1 < N)
    (row : ∀ h < N, h ≠ 1 → k h = 0)

include row in
theorem coefficient {ι : Type} [Fintype ι] (T : ι → Tableau N k)
    (indep : LinearIndependent ℂ (polynomial ∘ T)) (c : ι → ℂ) (t : Tableau N k)
    (eq : ∑ i, c i • polynomial (T i) = polynomial t) (i : ι) :
    c i = indicator label (word rank t) (label (word rank (T i))) := by
  rw [expansion_coeff rank row T indep c t eq i]
  simp only [indicator, Matrix.of_apply, counts_eq]

/-- Index the rows by words and the columns by multisets. Each entry
    extracts the corresponding monomial from the product of minors. -/
def filling : Matrix (Word N (k 1)) (Sym (Fin N) (k 1)) ℂ :=
  Matrix.of fun x s => extract (counts (onto s).choose)
    (polynomial ((words rank row).symm x))

theorem filling_eq : filling rank row = indicator (label (k := N) (a := k 1)) := by
  ext x s
  have hx : word rank ((words rank row).symm x) = x := (words rank row).apply_symm_apply x
  simp only [filling, Matrix.of_apply, extract_polynomial rank row, hx, counts_eq,
    (onto s).choose_spec, indicator]

theorem gram_eq :
    (filling rank row)ᴴ * filling rank row =
      diagonal (fun s => ((Finset.univ.filter fun x => label x = s).card : ℂ)) := by
  rw [filling_eq, raw_gram _ onto]

def minors (g : unitaryGroup (Fin N) ℂ) : Matrix (Word N (k 1)) (Word N (k 1)) ℂ :=
  Matrix.of fun x y => minorProduct g.val ((words rank row).symm x) ((words rank row).symm y)

theorem minors_eq (g : unitaryGroup (Fin N) ℂ) :
    minors rank row g = (repeated (k 1) g).val := by
  ext x y
  have hx (z) : word rank ((words rank row).symm z) = z := (words rank row).apply_symm_apply z
  rw [minors, Matrix.of_apply, minor_entry rank row, hx, hx]

/-- A one-row version of the filling-matrix characterization, with
    a unique solution and explicit diagonal change of basis. -/
theorem schur_iff (g : unitaryGroup (Fin N) ℂ)
    (B : Matrix (Sym (Fin N) (k 1)) (Sym (Fin N) (k 1)) ℂ) :
    minors rank row g * filling rank row = filling rank row * B ↔
      B = rescale label (symPower N (k 1) g).val := by
  rw [minors_eq, filling_eq]
  exact raw_iff label onto (invariant (k 1) g) B

end Inequality.Ramification.Symmetric
end
