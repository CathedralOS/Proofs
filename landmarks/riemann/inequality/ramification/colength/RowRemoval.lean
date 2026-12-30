import ReceiveElimination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Module.Submodule.Basic

noncomputable section
namespace Inequality.Divisibility.Colength
open Matrix Finset

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {n m : ℕ} {z : R} {N : Submodule R V}

/-- One square matrix carries the whole family into N. -/
def Carries (N : Submodule R V) (z : R) (x : Fin n → V) : Prop :=
  ∃ A : Matrix (Fin n) (Fin n) R, A.det ∣ z ∧ ∀ i, ∑ k, A i k • x k ∈ N

variable {x : Fin (n + 1) → V}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)

private theorem clear_rows (p : Fin (n + 1))
    (divides : ∀ i, A p (Fin.last n) ∣ A i (Fin.last n))
    (good : ∀ i, ∑ k, A i k • x k ∈ N)
    (s : Finset (Fin (n + 1))) :
    ∃ B : Matrix (Fin (n + 1)) (Fin (n + 1)) R,
      B.det = A.det ∧ (∀ i, ∑ k, B i k • x k ∈ N) ∧
      (∀ i ∉ s, B i = A i) ∧ B p = A p ∧
      ∀ i ∈ s, i ≠ p → B i (Fin.last n) = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A, rfl, good, by simp, rfl, by simp⟩
  | @insert i s fresh ih =>
    obtain ⟨B, det, rows, keep, pivot, zeros⟩ := ih
    by_cases eq : i = p
    · refine ⟨B, det, rows, fun j hj => keep j (fun h => hj (mem_insert_of_mem h)),
        pivot, ?_⟩
      intro j hj ne
      exact zeros j ((mem_insert.mp hj).resolve_left (fun h => ne (h.trans eq))) ne
    obtain ⟨c, hc⟩ := divides i
    refine ⟨B.updateRow i (B i + (-c) • B p), (det_updateRow_add_smul_self B eq _).trans det,
      ?_, ?_, (updateRow_ne (Ne.symm eq)).trans pivot, ?_⟩
    · intro j
      by_cases ji : j = i
      · subst j
        rw [updateRow_self]
        exact Transported.shear_row R (Fin (n+1) → R) V (· + ·) (· • ·)
          (fun r => ∑ k, r k • x k) (· + ·) (· • ·) Eq (· ∈ N)
          (fun _ _ e h => e.symm ▸ h)
          (fun _ _ => by simp only [Pi.add_apply, add_smul, sum_add_distrib])
          (fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum])
          (fun _ _ => N.add_mem) (fun a _ => N.smul_mem a)
          (B i) (B p) (-c) (rows i) (rows p)
      · rw [updateRow_ne ji]
        exact rows j
    · intro j hj
      simp only [mem_insert, not_or] at hj
      exact (updateRow_ne hj.1).trans (keep j hj.2)
    · intro j hj ne
      rcases mem_insert.mp hj with rfl | member
      · rw [updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, keep _ fresh, pivot,
          hc, neg_mul, mul_comm c, add_neg_cancel]
      · rw [updateRow_ne (show j ≠ i from fun he => fresh (he ▸ member))]
        exact zeros j member ne

/-- Keep the determinant budget when the last vector is discarded. -/
theorem discard (pivot : ∀ a : Fin (n+1) → R, ∃ p, ∀ i, a p ∣ a i)
    (h : Carries N z x) : Carries N z (x ∘ Fin.castSucc) := by
  obtain ⟨M, cost, rows⟩ := h
  obtain ⟨p, hp⟩ := pivot (fun i => M i (Fin.last n))
  obtain ⟨B, det, good, _, _, hz⟩ := clear_rows M p hp rows univ
  refine ⟨B.submatrix p.succAbove Fin.castSucc, ?_, fun i => ?_⟩
  · apply dvd_trans _ cost
    rw [← det, det_succ_column B (Fin.last n), Finset.sum_eq_single p, Fin.succAbove_last]
    · exact dvd_mul_left _ _
    · intro j hj ne
      rw [hz j hj ne, mul_zero, zero_mul]
    · simp
  · have row := good (p.succAbove i)
    rw [Fin.sum_univ_castSucc, hz _ (mem_univ _) (Fin.succAbove_ne _ _),
      zero_smul, add_zero] at row
    exact row

end Inequality.Divisibility.Colength
end
