import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

noncomputable section
namespace Inequality.Adic.Metrics.Traces
open Matrix Polynomial Finset

variable {R : Type*} [CommRing R] {t : ℕ}

/-- Polynomial Jacobi identity, valid even when the matrix is singular. -/
theorem jacobi (A B : Matrix (Fin t) (Fin t) R[X])
    (d : ∀ i j, derivative (A i j) = B i j) :
    derivative A.det = (A.adjugate * B).trace := by
  have col (j : Fin t) : (A.adjugate * B) j j =
      (A.updateCol j (fun i => B i j)).det := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  rw [det_apply', map_sum, Matrix.trace]
  simp_rw [diag_apply, col, det_apply', derivative_intCast_mul, derivative_prod_finset,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j hj => sum_congr rfl fun σ _ => ?_
  apply congrArg (_ * ·)
  rw [← prod_erase_mul univ (fun i => A.updateCol j (fun k => B k j) (σ i) i) hj,
    updateCol_self, d]
  exact congrArg (· * B (σ j) j) (prod_congr rfl fun i h => (updateCol_ne (ne_of_mem_erase h)).symm)

variable (A : Matrix (Fin t) (Fin t) R)

/-- The polynomial numerator of the trace of the resolvent times A^k. -/
def numerator (k : ℕ) : R[X] :=
  ((1 - (X : R[X]) • A.map C).adjugate * (A.map C) ^ k).trace

theorem first : derivative A.charpolyRev = -numerator A 1 := by
  let M := A.map (C : R →+* R[X])
  have h : ∀ i j, derivative ((1 - (X : R[X]) • M) i j) = (-M) i j := by
    intro i j
    by_cases e : i = j <;> simp [M, e]
  rw [charpolyRev, jacobi _ _ h, Matrix.mul_neg, Matrix.trace_neg, numerator, pow_one]

theorem recurrence (k : ℕ) :
    numerator A k = X * numerator A (k + 1) + A.charpolyRev * C (A ^ k).trace := by
  let M := A.map (C : R →+* R[X])
  let B := 1 - (X : R[X]) • M
  have tr : (M ^ k).trace = C (A ^ k).trace := by
    change (C.mapMatrix A ^ k).trace = _
    rw [← map_pow]
    simp [RingHom.mapMatrix_apply, Matrix.trace]
  have h : B.adjugate * M ^ k - (X : R[X]) • (B.adjugate * M ^ (k + 1)) =
      A.charpolyRev • M ^ k := by
    calc _ = B.adjugate * (1 - (X : R[X]) • M) * M ^ k := by
            rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.sub_mul, Matrix.smul_mul,
              Matrix.mul_assoc, pow_succ']
         _ = _ := by
            change B.adjugate * B * M ^ k = B.det • M ^ k
            rw [adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have ht := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, tr, smul_eq_mul, smul_eq_mul] at ht
  exact sub_eq_iff_eq_add'.mp ht

end Inequality.Adic.Metrics.Traces
end
