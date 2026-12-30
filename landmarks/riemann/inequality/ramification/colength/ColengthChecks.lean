import FamilyExtension

namespace Inequality.Divisibility.Colength

/-- Each coordinate separately costs two. A shared budget of two fails. -/
private def evenPair : Submodule ℤ (Fin 2 → ℤ) where
  carrier := {x | ∀ i, 2 ∣ x i}
  zero_mem' := fun _ => dvd_zero _
  add_mem' h k i := dvd_add (h i) (k i)
  smul_mem' c _ h i := dvd_mul_of_dvd_right (h i) c

private def unitVector (i j : Fin 2) : ℤ := if i = j then 1 else 0

example (i : Fin 2) : Carries evenPair 2 (fun _ : Fin 1 => unitVector i) := by
  refine ⟨Matrix.of (fun _ _ => 2), by simp, fun _ j => ?_⟩
  change 2 ∣ (∑ _k : Fin 1, (2 : ℤ) • unitVector i) j
  simp

example : ¬ Carries evenPair 2 unitVector := by
  rintro ⟨A, cost, rows⟩
  have even (i j : Fin 2) : 2 ∣ A i j := by
    have h : 2 ∣ (∑ k, A i k • unitVector k) j := rows i j
    simpa [Finset.sum_apply, unitVector] using h
  have large : 2 * 2 ∣ A.det := by
    rw [Matrix.det_fin_two]
    exact dvd_sub (mul_dvd_mul (even 0 0) (even 1 1)) (mul_dvd_mul (even 0 1) (even 1 0))
  exact (by decide : ¬ (2 : ℤ) * 2 ∣ 2) (large.trans cost)

example : Carries evenPair 4 unitVector := by
  refine ⟨!![2, 0; 0, 2], by norm_num [Matrix.det_fin_two], fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_two, unitVector]

end Inequality.Divisibility.Colength
