import SingleRow
import SymmetricPower

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open Weights.SingleRow Finset

variable {N : ℕ} {k : ℕ → ℕ} (rank : 1 < N)
    (row : ∀ h < N, h ≠ 1 → k h = 0)

include row in
theorem word_injective : Function.Injective (word (k := k) rank) := by
  intro T U eq
  funext h j i
  by_cases h1 : h.val = 1
  · have same : h = ⟨1, rank⟩ := Fin.ext h1
    subst h
    have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    exact congrFun eq j
  · exact False.elim ((Nat.not_lt_zero j.val) (row h h.isLt h1 ▸ j.isLt))

include row in
def words : Tableau N k ≃ Word N (k 1) :=
  Equiv.ofBijective (word rank) ⟨word_injective rank row, word_surjective rank⟩

/-- The matrix of products of minors specialized to a single place. -/
def minorProduct (g : Matrix (Fin N) (Fin N) ℂ) (T U : Tableau N k) : ℂ :=
  ∏ h : Fin N, ∏ j : Fin (k h), (g.submatrix (T h j) (U h j)).det

include row in
theorem minor_entry (g : unitaryGroup (Fin N) ℂ) (T U : Tableau N k) :
    minorProduct g.val T U = (repeated (k 1) g).val (word rank T) (word rank U) := by
  unfold minorProduct
  rw [prod_eq_single_of_mem (⟨1, rank⟩ : Fin N) (mem_univ _)]
  · change (∏ j : Fin (k 1), (g.val.submatrix (T ⟨1, rank⟩ j) (U ⟨1, rank⟩ j) :
      Matrix (Fin 1) (Fin 1) ℂ).det) = ∏ j, g.val (word rank T j) (word rank U j)
    simp [word]
  · intro h _ ne
    have hk := row h h.isLt (fun eq => ne (Fin.ext eq))
    have : IsEmpty (Fin (k h)) := by rw [hk]; infer_instance
    exact prod_of_isEmpty _

theorem counts_eq {a : ℕ} (x y : Word N a) :
    counts x = counts y ↔ label x = label y := by
  constructor
  · intro eq
    apply Subtype.ext
    have h := congrArg (fun d => Finsupp.toMultiset d.val) eq
    exact (toMultiset_counts x).symm.trans (h.trans (toMultiset_counts y))
  · intro eq
    apply Subtype.ext
    apply Finsupp.orderIsoMultiset.injective
    exact (toMultiset_counts x).trans ((congrArg Subtype.val eq).trans (toMultiset_counts y).symm)

end Inequality.Ramification.Symmetric
end
