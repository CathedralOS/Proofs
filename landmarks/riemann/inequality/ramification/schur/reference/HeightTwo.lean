import BasisIndicator

open Matrix MvPolynomial New
namespace Reference

/-- The one-row assumption matters. At a column of height two the
    determinant vanishes on all ones, unlike any monomial of coefficient one. -/
theorem two_rows : ¬ Single (minor ℂ (id : Fin 2 → Fin 2)) := by
  rintro ⟨d, eq⟩
  have bad := congrArg (eval fun _ => (1 : ℂ)) eq
  simp [minor, Matrix.det_fin_two, eval_monomial] at bad

end Reference
