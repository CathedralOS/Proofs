import UnitaryTrace

namespace Inequality.Ramification.Trace
open Matrix
open scoped Matrix

/-- At equality, minus the identity has trace defect 2 in degree one,
    divisible by the scale 2 with integral quotient -1. -/
theorem boundary :
    ∃ U : Matrix (Fin 1) (Fin 1) ℂ, U ∈ unitaryGroup (Fin 1) ℂ ∧
      U.trace - 1 = 2 * (-1 : ℂ) ∧ ‖U.trace - 1‖ = 2 ∧ U ≠ 1 := by
  refine ⟨-1, ⟨by simp, by simp⟩, ?_, ?_, ?_⟩
  · norm_num
  · rw [show (-1 : Matrix (Fin 1) (Fin 1) ℂ).trace - 1 = -(2 : ℂ) by norm_num]
    simp
  · intro h
    have e := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) h
    norm_num at e

/-- Even invertibility and trace equal to the dimension do not
    recover the identity when unitarity is dropped. -/
theorem shear :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ, U.det = 1 ∧ U.trace = 2 ∧ U ≠ 1 := by
  refine ⟨!![1, 1; 0, 1], ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two]
  · norm_num [Matrix.trace, Fin.sum_univ_two]
  · intro h
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    norm_num at e

end Inequality.Ramification.Trace
