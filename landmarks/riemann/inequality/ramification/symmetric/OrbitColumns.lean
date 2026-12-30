import TensorAction
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {X S : Type} [Fintype X] [DecidableEq S] (p : X → S)

/-- Each column is the indicator of one fiber, divided by the
    square root of its size. -/
def scale (s : S) : ℂ := (Real.sqrt ((Finset.univ.filter fun x => p x = s).card : ℝ) : ℂ)

def columns : Matrix X S ℂ := Matrix.of fun x s => if p x = s then (scale p s)⁻¹ else 0

theorem scale_sq (s : S) :
    scale p s ^ 2 = ((Finset.univ.filter fun x => p x = s).card : ℂ) := by
  rw [scale, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]

theorem nonzero (surj : Function.Surjective p) (s : S) : scale p s ≠ 0 := by
  obtain ⟨x, hx⟩ := surj s
  have pos : 0 < (Finset.univ.filter fun y => p y = s).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
  exact fun h => (Nat.cast_ne_zero.mpr pos.ne' : ((Finset.univ.filter fun y => p y = s).card : ℂ) ≠ 0)
    (by rw [← scale_sq, h, zero_pow (by decide)])

theorem isometry (surj : Function.Surjective p) : (columns p)ᴴ * columns p = 1 := by
  ext s t
  rw [Matrix.mul_apply]
  by_cases eq : s = t
  · subst t
    have fixed : star (scale p s) = scale p s := by simp [scale]
    have entry (x : X) : (columns p)ᴴ s x * columns p x s =
        if p x = s then (scale p s)⁻¹ * (scale p s)⁻¹ else 0 := by
      by_cases h : p x = s <;> simp [columns, h, fixed]
    simp only [entry, Matrix.one_apply_eq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← scale_sq, ← mul_inv,
      ← sq, mul_inv_cancel₀ (pow_ne_zero 2 (nonzero p surj s))]
  · rw [Matrix.one_apply_ne eq]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : p x = s <;> simp [columns, hx, eq]

variable [Fintype S]

theorem projects {M : Matrix X S ℂ} (surj : Function.Surjective p)
    (fixed : ∀ x y, p x = p y → ∀ s, M x s = M y s) :
    columns p * ((columns p)ᴴ * M) = M := by
  let N : Matrix S S ℂ := Matrix.of fun i j => scale p i * M (surj i).choose j
  have eq : columns p * N = M := by
    ext x j
    rw [Matrix.mul_apply, Finset.sum_eq_single (p x)]
    · simp only [columns, N, Matrix.of_apply, ite_true, eq_self]
      rw [inv_mul_cancel_left₀ (nonzero p surj _)]
      exact fixed _ _ (surj (p x)).choose_spec j
    · intro y _ ne
      simp [columns, Ne.symm ne]
    · simp
  rw [← eq, ← Matrix.mul_assoc (columns p)ᴴ, isometry p surj, Matrix.one_mul]

end Inequality.Ramification.Symmetric
end
