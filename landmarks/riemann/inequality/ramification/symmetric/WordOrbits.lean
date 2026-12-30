import TensorAction
import Mathlib.Data.Sym.Card
import Mathlib.Data.Fin.Tuple.Sort

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {k a : ℕ}

abbrev Word (k a : ℕ) := Fin a → Fin k

def label (x : Word k a) : Sym (Fin k) a := ⟨List.ofFn x, by simp⟩

theorem onto : Function.Surjective (label (k := k) (a := a)) := by
  rintro ⟨s, hs⟩
  subst a
  induction s using Quotient.inductionOn with
  | _ l =>
    refine ⟨l.get, ?_⟩
    apply Subtype.ext
    change (↑(List.ofFn l.get) : Multiset (Fin k)) = ↑l
    rw [List.ofFn_get]

theorem label_perm (x : Word k a) (e : Equiv.Perm (Fin a)) : label (x ∘ e) = label x :=
  Subtype.ext (Quotient.sound (e.ofFn_comp_perm x))

theorem orbit {x y : Word k a} (h : label x = label y) :
    ∃ e : Equiv.Perm (Fin a), x ∘ e = y := by
  have hxy : List.Perm (List.ofFn x) (List.ofFn y) := Quotient.exact (congrArg Subtype.val h)
  have perm := ((Tuple.sort x).ofFn_comp_perm x).trans (hxy.trans
    ((Tuple.sort y).ofFn_comp_perm y).symm)
  have eq : x ∘ Tuple.sort x = y ∘ Tuple.sort y :=
    List.ofFn_injective <| perm.eq_of_pairwise'
      (Tuple.monotone_sort x).sortedLE_ofFn.pairwise
      (Tuple.monotone_sort y).sortedLE_ofFn.pairwise
  refine ⟨(Tuple.sort y).symm.trans (Tuple.sort x), ?_⟩
  funext i
  simpa [Function.comp_def] using congrFun eq ((Tuple.sort y).symm i)

end Inequality.Ramification.Symmetric
end
