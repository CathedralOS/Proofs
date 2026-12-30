/-
Tableau and polynomial specialize grh-lean 72fead102f663d5c7a407964a13dc0cf9d977207,
grh/src/Lib/GLn/SchurModule/Basic.lean (Apache-2.0, see LICENSE).
The argument here extracts coordinates directly using polynomial coefficients.
-/
import SourceWeights

noncomputable section
namespace Inequality.Ramification.Weights.SingleRow
open Finset MvPolynomial

variable {N : ℕ} {k : ℕ → ℕ}

abbrev Tableau (N : ℕ) (k : ℕ → ℕ) := (h : Fin N) → Fin (k h) → Fin h → Fin N

def polynomial (T : Tableau N k) : MvPolynomial (Fin N × ℕ) ℂ :=
  ∏ h : Fin N, ∏ j : Fin (k h),
    (Matrix.of fun a b : Fin h => X (T h j a, b.val) : Matrix _ _ (MvPolynomial _ ℂ)).det

abbrev Exponents (N a : ℕ) := ↥((univ : Finset (Fin N)).finsuppAntidiag a)

theorem toMultiset_counts {a : ℕ} (w : Fin a → Fin N) :
    Finsupp.toMultiset (∑ i, Finsupp.single (w i) 1) = ↑(List.ofFn w) := by
  rw [Finsupp.toMultiset_sum]
  simp_rw [Finsupp.toMultiset_single, one_smul]
  have h := Multiset.sum_map_singleton (univ.val.map w)
  rw [Multiset.map_map] at h
  exact h.trans (Fin.univ_val_map w)

def counts {a : ℕ} (w : Fin a → Fin N) : Exponents N a :=
  ⟨∑ i, Finsupp.single (w i) 1, by
    rw [mem_finsuppAntidiag']
    refine ⟨?_, subset_univ _⟩
    simpa only [Finsupp.card_toMultiset, Multiset.coe_card, List.length_ofFn] using!
      congrArg Multiset.card (toMultiset_counts w)⟩

theorem counts_surjective (N a : ℕ) : Function.Surjective (@counts N a) := by
  rintro ⟨d, hd⟩
  let l := d.toMultiset.toList
  have len : l.length = a := by
    simp only [l, Multiset.length_toList, Finsupp.card_toMultiset]
    exact (mem_finsuppAntidiag'.mp hd).1
  subst a
  refine ⟨l.get, Subtype.ext ?_⟩
  apply Finsupp.orderIsoMultiset.injective
  exact (toMultiset_counts l.get).trans (by rw [List.ofFn_get]; exact Multiset.coe_toList _)

variable (rank : 1 < N)

def word (T : Tableau N k) : Fin (k 1) → Fin N := fun j => T ⟨1, rank⟩ j 0

theorem word_surjective : Function.Surjective (word (k := k) rank) := by
  intro w
  let t : Tableau N k := fun h j _ =>
    if e : h.val = 1 then w (Fin.cast (congrArg k e) j) else ⟨1, rank⟩
  exact ⟨t, funext fun j => by simp [word, t]⟩

variable (row : ∀ h < N, h ≠ 1 → k h = 0)

include row in
theorem polynomial_eq (T : Tableau N k) :
    polynomial T = rename (fun i => (i, 0))
      (monomial (counts (word rank T)).val 1) := by
  unfold polynomial
  rw [prod_eq_single_of_mem (⟨1, rank⟩ : Fin N) (mem_univ _)]
  · change (∏ j : Fin (k 1), (Matrix.of fun a b : Fin 1 =>
      X (T ⟨1, rank⟩ j a, b.val) : Matrix _ _ (MvPolynomial _ ℂ)).det) = _
    simp [counts, word, monomial_sum_one, ← X.eq_1, map_prod]
  · intro h _ ne
    have hk := row h h.isLt (fun eq => ne (Fin.ext eq))
    have : IsEmpty (Fin (k h)) := by rw [hk]; infer_instance
    exact prod_of_isEmpty _

end Inequality.Ramification.Weights.SingleRow
