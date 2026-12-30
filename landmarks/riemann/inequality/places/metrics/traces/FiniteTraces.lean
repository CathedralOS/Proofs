import ReceiveTriangular
import TraceRecurrence
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Eigenspace.Zero

noncomputable section
namespace Inequality.Adic.Metrics.Traces
open Matrix Polynomial Finset Module

variable {K : Type*} [Field K] [CharZero K] {t : ℕ}

/-- At degree n the numerator for power k only needs traces through n+k.
    This triangular recurrence includes the empty matrix. -/
theorem coefficients (A B : Matrix (Fin t) (Fin t) K)
    (h : ∀ k ∈ Icc 1 t, (A ^ k).trace = (B ^ k).trace)
    (n : ℕ) (hn : n ≤ t) :
    A.charpolyRev.coeff n = B.charpolyRev.coeff n ∧
      ∀ k, 1 ≤ k → n + k ≤ t → (numerator A k).coeff n = (numerator B k).coeff n := by
  let active (i k : ℕ) := 1 ≤ k ∧ i + k ≤ t
  let power (k : ℕ) := (A ^ k).trace = (B ^ k).trace
  let same (i : ℕ) := A.charpolyRev.coeff i = B.charpolyRev.coeff i
  let equal (i k : ℕ) := (numerator A k).coeff i = (numerator B k).coeff i
  let row (i : ℕ) := same i ∧ ∀ k, 1 ≤ k → i + k ≤ t → equal i k
  refine Transported.triangular ℕ 0 1 Nat.succ (· ≤ t) active power same equal row
    (fun _ lead cols => ⟨lead, fun k hk hkt => cols k ⟨hk, hkt⟩⟩)
    (fun _ prior k a => prior.2 k a.1 a.2)
    (fun P start step => Nat.rec (motive := fun i => i ≤ t → P i)
      (fun _ => start) (fun i ih hi => step i hi (ih (Nat.le_of_succ_le hi))))
    (fun _ hi => ⟨le_rfl, hi⟩)
    (fun i k a => ⟨a.1, (Nat.add_le_add_right (Nat.zero_le i) k).trans a.2⟩)
    (fun i k a => ⟨a.1.trans (Nat.le_succ k),
      by simpa only [Nat.succ_add, Nat.add_succ] using a.2⟩)
    (fun k a => h k (mem_Icc.mpr ⟨a.1, by simpa only [Nat.zero_add] using a.2⟩))
    ?_ ?_ ?_ ?_ n hn
  · simp [same, coeff_zero_eq_eval_zero]
  · intro k lead tr
    unfold equal
    rw [recurrence A, recurrence B, coeff_add, coeff_add, coeff_X_mul_zero,
      coeff_X_mul_zero, coeff_mul_C, coeff_mul_C, lead, tr]
  · intro i prev
    have ne : (i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    apply mul_right_cancel₀ ne
    rw [← coeff_derivative, ← coeff_derivative, first A, first B, coeff_neg, coeff_neg, prev]
  · intro i k lead tr prev
    unfold equal
    rw [recurrence A, recurrence B, coeff_add, coeff_add, coeff_X_mul, coeff_X_mul,
      coeff_mul_C, coeff_mul_C, lead, tr, prev]

theorem characteristic (A B : Matrix (Fin t) (Fin t) K)
    (h : ∀ k ∈ Icc 1 t, (A ^ k).trace = (B ^ k).trace) :
    A.charpoly = B.charpoly := by
  ext i
  by_cases hi : i ≤ t
  · have eq := (coefficients A B h (t - i) (Nat.sub_le _ _)).1
    rw [← reverse_charpoly, ← reverse_charpoly, coeff_reverse, coeff_reverse,
      charpoly_natDegree_eq_dim, charpoly_natDegree_eq_dim, Fintype.card_fin,
      revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hi] at eq
    exact eq
  · rw [coeff_eq_zero_of_natDegree_lt, coeff_eq_zero_of_natDegree_lt] <;>
      simpa [Matrix.charpoly_natDegree_eq_dim] using Nat.lt_of_not_ge hi

variable {V W : Type*} [AddCommGroup V] [Module K V] [Module.Finite K V]
    [AddCommGroup W] [Module K W] [Module.Finite K W]

theorem charpoly (A : End K V) (B : End K W)
    (ha : finrank K V = t) (hb : finrank K W = t)
    (h : ∀ k ∈ Icc 1 t, LinearMap.trace K V (A ^ k) = LinearMap.trace K W (B ^ k)) :
    A.charpoly = B.charpoly := by
  let a := Module.finBasisOfFinrankEq K V ha
  let b := Module.finBasisOfFinrankEq K W hb
  rw [← A.charpoly_toMatrix a, ← B.charpoly_toMatrix b]
  refine characteristic _ _ fun k hk => ?_
  rw [LinearMap.toMatrix_pow, LinearMap.toMatrix_pow,
    ← LinearMap.trace_eq_matrix_trace, ← LinearMap.trace_eq_matrix_trace]
  exact h k hk

theorem matched (A : End K V) (B : End K W)
    (ha : finrank K V = t) (hb : finrank K W = t)
    (h : ∀ k ∈ Icc 1 t, LinearMap.trace K V (A ^ k) = LinearMap.trace K W (B ^ k))
    (μ : K) : finrank K (A.maxGenEigenspace μ) = finrank K (B.maxGenEigenspace μ) := by
  rw [LinearMap.finrank_maxGenEigenspace_eq, LinearMap.finrank_maxGenEigenspace_eq,
    charpoly A B ha hb h]

end Inequality.Adic.Metrics.Traces
end
