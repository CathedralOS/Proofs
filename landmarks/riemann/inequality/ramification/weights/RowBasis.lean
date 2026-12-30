import SingleRow

noncomputable section
namespace Inequality.Ramification.Weights.SingleRow
open Finset MvPolynomial

variable {N : ℕ} {k : ℕ → ℕ} (rank : 1 < N) (row : ∀ h < N, h ≠ 1 → k h = 0)

def select (d : Exponents N (k 1)) : Tableau N k :=
  Function.surjInv ((counts_surjective N (k 1)).comp (word_surjective (k := k) rank)) d

theorem select_counts (d : Exponents N (k 1)) :
    counts (word rank (select rank d : Tableau N k)) = d :=
  Function.rightInverse_surjInv
    ((counts_surjective N (k 1)).comp (word_surjective (k := k) rank)) d

def extract {a : ℕ} (d : Exponents N a) :
    MvPolynomial (Fin N × ℕ) ℂ →ₗ[ℂ] ℂ :=
  (lcoeff ℂ d.val).comp (rename Prod.fst).toLinearMap

include row

theorem extract_polynomial (d : Exponents N (k 1)) (T : Tableau N k) :
    extract d (polynomial T) = if counts (word rank T) = d then 1 else 0 := by
  change (rename Prod.fst (polynomial T)).coeff d.val = _
  rw [polynomial_eq rank row, rename_rename, show Prod.fst ∘
    (fun i : Fin N => ((i, 0) : Fin N × ℕ)) = id from rfl, rename_id_apply, coeff_monomial]
  by_cases h : counts (word rank T) = d
  · rw [h, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right (show (counts (word rank T)).val ≠ d.val from fun e => h (Subtype.ext e)),
      ite_eq_right h]

/-- Explicit representatives give a basis with no hypothesis on a tableau set. -/
theorem selected_basis :
    LinearIndependent ℂ (fun d => polynomial (select rank d : Tableau N k)) ∧
    ∀ T : Tableau N k, polynomial T ∈ Submodule.span ℂ
      (Set.range fun d => polynomial (select rank d : Tableau N k)) := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro g eq d
    have hit := congrArg (extract d) eq
    simpa [map_sum, extract_polynomial rank row, select_counts] using hit
  · intro T
    apply Submodule.subset_span
    exact ⟨counts (word rank T), by dsimp only; rw [polynomial_eq rank row, select_counts, polynomial_eq rank row]⟩

/-- Every linearly independent spanning choice of these minor products has
one representative per exponent vector. No tableau ordering is required. -/
theorem any_basis {ι : Type} (T : ι → Tableau N k)
    (indep : LinearIndependent ℂ (polynomial ∘ T))
    (span : ∀ t : Tableau N k, polynomial t ∈ Submodule.span ℂ (Set.range (polynomial ∘ T))) :
    Function.Bijective (fun i => counts (word rank (T i))) := by
  constructor
  · intro i j eq
    dsimp only at eq
    apply indep.injective
    change polynomial (T i) = polynomial (T j)
    rw [polynomial_eq rank row, polynomial_eq rank row, eq]
  · intro d
    by_contra miss
    have vanishes : Submodule.span ℂ (Set.range (polynomial ∘ T)) ≤ LinearMap.ker (extract d) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change extract d (polynomial (T i)) = 0
      rw [extract_polynomial rank row]
      exact ite_eq_right (fun eq => miss ⟨i, eq⟩)
    have eq := LinearMap.mem_ker.mp (vanishes (span (select rank d)))
    rw [extract_polynomial rank row, select_counts, ite_eq_left rfl] at eq
    exact one_ne_zero eq


/-- A coefficient in any independent family is the indicator of matching
multiplicities. In particular the result is independent of the filling order. -/
theorem expansion_coeff {ι : Type} [Fintype ι] (T : ι → Tableau N k)
    (indep : LinearIndependent ℂ (polynomial ∘ T)) (c : ι → ℂ) (t : Tableau N k)
    (eq : ∑ i, c i • polynomial (T i) = polynomial t) (i : ι) :
    c i = if counts (word rank t) = counts (word rank (T i)) then 1 else 0 := by
  classical
  have hit := congrArg (extract (counts (word rank (T i)))) eq
  rw [map_sum, extract_polynomial rank row, sum_eq_single_of_mem i (mem_univ _)] at hit
  · simpa only [map_smul, extract_polynomial rank row, ite_true, eq_self, smul_eq_mul, mul_one] using hit
  · intro j _ ne
    have different : counts (word rank (T j)) ≠ counts (word rank (T i)) := by
      intro h
      apply ne
      apply indep.injective
      change polynomial (T j) = polynomial (T i)
      rw [polynomial_eq rank row, polynomial_eq rank row, h]
    rw [map_smul, extract_polynomial rank row, ite_eq_right different, smul_zero]

/-- Expanding an arbitrary filling in the explicit representatives. -/
theorem expansion (t : Tableau N k) :
    ∑ d : Exponents N (k 1), (if counts (word rank t) = d then (1 : ℂ) else 0) •
      polynomial (select rank d : Tableau N k) = polynomial t := by
  rw [sum_eq_single_of_mem (counts (word rank t)) (mem_univ _)]
  · rw [ite_eq_left rfl, one_smul, polynomial_eq rank row, select_counts, polynomial_eq rank row]
  · intro d _ ne
    rw [ite_eq_right ne.symm, zero_smul]

end Inequality.Ramification.Weights.SingleRow

namespace Inequality.Ramification.Weights
open New Quadratic.Level SingleRow
attribute [local instance] Quadratic.Level.residueClass

theorem sym_counts {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff)) (τ : Label D)
    (w : Fin (degree D τ) → Fin (width D)) :
    symEquiv D τ ⟨List.ofFn w, by simp⟩ = counts w := by
  apply Subtype.ext
  apply Finsupp.ext
  intro i
  have h := congrArg (Multiset.count i) (toMultiset_counts w)
  rw [Finsupp.count_toMultiset] at h
  exact h.symm

end Inequality.Ramification.Weights
