import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace Inequality.Ramification.Trace
open Matrix
open scoped ComplexOrder Matrix

variable {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}

theorem bound (h : U ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    ‖U.trace - d‖ ≤ 2 * (d : ℝ) := by
  have t : ‖U.trace‖ ≤ (d : ℝ) := by
    unfold Matrix.trace
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      entry_norm_bound_of_unitary h i i).trans (by simp))
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_natCast]
  linarith

/-- Equality in the unitary trace bound forces the identity.
    Apply positivity to the squared distance to the identity. -/
theorem rigid (h : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (t : U.trace = d) : U = 1 := by
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  have unit : Uᴴ * U = 1 := h.1
  rw [conjTranspose_sub, conjTranspose_one, sub_mul, mul_sub, unit,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_sub, trace_sub, trace_conjTranspose, t]
  simp

end Inequality.Ramification.Trace
