import Signs
import ReceivePivot

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical

variable {A : Type} [AddCommGroup A]

theorem omitted {V : Type} [One V] [Fintype V] (f g : V → A)
    (hf : ∑ u, f u = 0) (hg : ∑ u, g u = 0)
    (agree : ∀ u, u ≠ 1 → f u = g u) : f 1 = g 1 := by
  have split (q : V → A) (h : ∑ u, q u = 0) : q 1 + ∑ u : Away V, q u.val = 0 := by
    rwa [← sum_subtype (univ.erase (1 : V)) (p := fun u => u ≠ 1) (by simp) q,
      add_sum_erase _ _ (mem_univ _)]
  exact Transported.pivot A (Away V) (· + ·) 0 (fun q => ∑ u, q u) Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm) (fun x _ _ => congrArg (x + ·))
    (fun _ _ _ => add_right_cancel) (fun _ _ h => sum_congr rfl fun i _ => h i)
    _ _ (fun u => f u.val) (fun u => g u.val) (split f hf) (split g hg)
    (fun u => agree u.val u.property)

variable {I : Type} [Fintype I] [DecidableEq I] {U : I → Type} [∀ i, CommGroup (U i)]
    [∀ i, Fintype (U i)]

def Balanced (F : (∀ i, U i) → A) : Prop :=
  ∀ x i, ∑ u : U i, F (x * Pi.mulSingle i u) = 0

/-- Each new identity coordinate costs one use of the marginal equation. -/
theorem determine (F H : (∀ i, U i) → A) (hf : Balanced F) (hh : Balanced H)
    (agree : ∀ y : Interior U, F (fun i => (y i).val) = H (fun i => (y i).val)) :
    F = H := by
  let anchors (x : ∀ i, U i) := univ.filter fun i => x i = 1
  funext x
  induction hn : (anchors x).card using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases none : ∀ i, x i ≠ 1
    · exact agree fun i => ⟨x i, none i⟩
    obtain ⟨i, hi⟩ := not_forall.mp none
    have fixed : x i = 1 := not_not.mp hi
    have rest (u : U i) (hu : u ≠ 1) :
        F (x * Pi.mulSingle i u) = H (x * Pi.mulSingle i u) := by
      refine ih _ ?_ _ rfl
      rw [← hn]
      apply card_lt_card
      constructor
      · intro j hj
        by_cases h : j = i
        · subst j
          simp [anchors, fixed, hu] at hj
        · simpa [anchors, Pi.mulSingle_eq_of_ne h] using hj
      · intro sub
        have hit := sub (show i ∈ anchors x by simp [anchors, fixed])
        simp [anchors, fixed, hu] at hit
    simpa using omitted _ _ (hf x i) (hh x i) rest

end Inequality.Ramification.Contrast
end
