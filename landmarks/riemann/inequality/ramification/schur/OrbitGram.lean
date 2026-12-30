import OrbitColumns

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {X S : Type} [Fintype X] [DecidableEq S] [Fintype S] (p : X → S)

def indicator : Matrix X S ℂ := Matrix.of fun x s => if p x = s then 1 else 0

def rescale (R : Matrix S S ℂ) : Matrix S S ℂ :=
  Matrix.of fun s t => (scale p s)⁻¹ * (R s t * scale p t)

theorem raw_columns (surj : Function.Surjective p) :
    indicator p = columns p * diagonal (scale p) := by
  ext x s
  rw [Matrix.mul_diagonal]
  by_cases h : p x = s <;> simp [indicator, columns, h, nonzero p surj s]

theorem raw_gram (surj : Function.Surjective p) :
    (indicator p)ᴴ * indicator p =
      diagonal (fun s => ((Finset.univ.filter fun x => p x = s).card : ℂ)) := by
  rw [raw_columns p surj, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (columns p)ᴴ,
    isometry p surj, Matrix.one_mul, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  have fixed : star (scale p s) = scale p s := by simp [scale]
  change star (scale p s) * scale p s = _
  rw [fixed, ← sq, scale_sq]

/-- An intertwining equation in filling coordinates uniquely determines
    the matrix. Its entries differ by the ratio of the two orbit scales. -/
theorem raw_iff (surj : Function.Surjective p) {T : Matrix X X ℂ} {R : Matrix S S ℂ}
    (stable : T * columns p = columns p * R) (B : Matrix S S ℂ) :
    T * indicator p = indicator p * B ↔ B = rescale p R := by
  rw [raw_columns p surj, ← Matrix.mul_assoc, stable, Matrix.mul_assoc, Matrix.mul_assoc]
  have cancel (U V : Matrix S S ℂ) : columns p * U = columns p * V ↔ U = V := by
    constructor
    · intro h
      have eq := congrArg ((columns p)ᴴ * ·) h
      simpa only [← Matrix.mul_assoc, isometry p surj, Matrix.one_mul] using eq
    · exact congrArg _
  rw [cancel]
  constructor
  · intro eq
    ext s t
    have h := congrArg (fun A : Matrix S S ℂ => A s t) eq
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at h
    rw [rescale, Matrix.of_apply, h, inv_mul_cancel_left₀ (nonzero p surj _)]
  · rintro rfl
    ext s t
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, rescale, Matrix.of_apply,
      mul_inv_cancel_left₀ (nonzero p surj _)]

end Inequality.Ramification.Symmetric
end
