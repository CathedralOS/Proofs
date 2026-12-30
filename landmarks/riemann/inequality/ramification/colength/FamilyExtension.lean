import RowRemoval

noncomputable section
namespace Inequality.Divisibility.Colength
open Matrix Finset

variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {n m : ℕ} {z : R} {N : Submodule R V}

variable (pivots : ∀ k, ∀ a : Fin (k + 1) → R, ∃ p, ∀ i, a p ∣ a i)

include pivots in
theorem take_first {x : Fin (n + m) → V} (h : Carries N z x) :
    Carries N z (x ∘ Fin.castAdd m) := by
  induction m with
  | zero => exact h
  | succ k ih => exact ih (discard (pivots _) h)

/-- Add arbitrary linear combinations of the old family, at zero
    additional determinant cost. The top block kills each new row. -/
theorem append {b : Fin m → V} (h : Carries N z b)
    (x : Fin n → V) (C : Matrix (Fin n) (Fin m) R)
    (hx : ∀ i, x i = ∑ k, C i k • b k) :
    Carries N z (Sum.elim x b ∘ finSumFinEquiv.symm) := by
  classical
  obtain ⟨A, cost, rows⟩ := h
  let D := fromBlocks (1 : Matrix (Fin n) (Fin n) R) (-C) 0 A
  have carries (i : Fin n ⊕ Fin m) :
      ∑ j, D i j • Sum.elim x b j ∈ N := by
    rw [Fintype.sum_sum_type]
    cases i with
    | inl i =>
      simp only [D, fromBlocks_apply₁₁, fromBlocks_apply₁₂, Sum.elim_inl, Sum.elim_inr,
        Matrix.neg_apply, neg_smul, sum_neg_distrib, Matrix.one_apply, ite_smul, zero_smul,
        one_smul, sum_ite_eq, mem_univ, ite_true, hx i, add_neg_cancel, zero_mem]
    | inr i =>
      simpa [D] using rows i
  let e : Fin (n+m) ≃ Fin n ⊕ Fin m := finSumFinEquiv.symm
  refine ⟨D.submatrix e e, ?_, fun i => ?_⟩
  · rw [det_submatrix_equiv_self]
    simpa [D, det_fromBlocks_zero₂₁] using cost
  · have row := carries (e i)
    rw [← e.sum_comp (fun j => D (e i) j • Sum.elim x b j)] at row
    exact row

include pivots in
theorem extend {b : Fin m → V} (h : Carries N z b)
    (x : Fin n → V) (C : Matrix (Fin n) (Fin m) R)
    (hx : ∀ i, x i = ∑ k, C i k • b k) : Carries N z x := by
  have reduced := take_first pivots (n := n) (m := m) (append h x C hx)
  have eq : (Sum.elim x b ∘ finSumFinEquiv.symm) ∘ Fin.castAdd m = x := by
    funext i
    simp
  rwa [eq] at reduced

end Inequality.Divisibility.Colength
end
