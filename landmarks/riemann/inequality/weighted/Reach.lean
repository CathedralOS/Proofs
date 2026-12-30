import Receive
import Compare
import Averaging

namespace Inequality.Weighted.Reference
variable (N : Type u) (R : Type v) (within : N → R → Prop) (budget : N → R)
  (next : N → N) (le : R → R → Prop) (zero : R) (decay : R → R)
  (positive : ∀ n, le zero (budget n))
  (cover : ∀ n, le (decay (budget n)) (budget (next n)))
  (relax : ∀ n x y, le x y → within n x → within n y)
  (choose : ∀ n x, le zero x → within n x → within (next n) (decay x))

include positive cover relax choose

theorem advance_gap (n : N) (prior : within n (budget n)) : within (next n) (budget (next n)) :=
  relax _ _ _ (cover n) (choose _ _ (positive n) prior)

theorem reach (start : N) (empty : within start (budget start))
    (induction : within start (budget start) →
      (∀ n, within n (budget n) → within (next n) (budget (next n))) → ∀ n, within n (budget n))
    (steps : N) : within steps (budget steps) :=
  induction empty (advance_gap N R within budget next le zero decay positive cover relax choose) steps

end Inequality.Weighted.Reference

open Lean Inequality.Weighted.Reference in
run_meta do
  liftM <| Receive.declareModule
    [(4, `Transported.advance_gap), (5, `Transported.reach)] (include_str "proof.json")
  Compare.check [(`Transported.advance_gap, ``advance_gap), (`Transported.reach, ``reach)]

namespace Inequality.Weighted
open Spread Real

-- Keep the family if the adjusted deficit is already nonpositive.
-- A negative contraction factor is safe only in the other branch.
theorem iterate {s t : ℕ} {G : Type} {b rate : ℝ} (A : G → Vec s →ₗ[ℂ] Vec t)
    (choose : ∀ F, ∃ g, gap b (F ⊔ (A g).range) ≤ (1 - rate) * gap b F) (l : ℕ) :
    ∃ u : Finset G, u.card ≤ l ∧
      gap b (⨆ g ∈ u, (A g).range) ≤ exp (-(l * rate)) * t := by
  classical
  let within := fun (n : ℕ) (x : ℝ) => ∃ u : Finset G, u.card ≤ n ∧ gap b (⨆ g ∈ u, (A g).range) ≤ x
  let budget := fun n : ℕ => exp (-(n * rate)) * t
  refine Transported.reach ℕ ℝ within budget Nat.succ (· ≤ ·) 0 (fun x => exp (-rate) * x)
    (fun _ => by unfold budget; positivity) ?_ ?_ ?_ 0 ?_ (fun base step => Nat.rec base step) l
  · intro n
    unfold budget
    rw [← mul_assoc, ← exp_add]
    push_cast
    ring_nf
    exact le_rfl
  · rintro n x y le ⟨u, card, bound⟩
    exact ⟨u, card, bound.trans le⟩
  · rintro n x nonneg ⟨u, card, bound⟩
    let F := ⨆ g ∈ u, (A g).range
    by_cases active : 0 < gap b F
    · obtain ⟨g, step⟩ := choose F
      refine ⟨insert g u, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ card), ?_⟩
      rw [Finset.iSup_insert, sup_comm]
      exact Transported.contract ℝ (· ≤ ·) (· * ·) (fun _ _ _ => le_trans) 0
        _ _ _ (exp (-rate)) _ (fun _ _ _ => mul_le_mul_of_nonneg_left)
        (fun _ _ _ => mul_le_mul_of_nonneg_right) step active.le bound
        (one_sub_le_exp_neg rate) (exp_pos _).le
    exact ⟨u, Nat.le.step card, (le_of_not_gt active).trans (by positivity)⟩
  · refine ⟨∅, le_rfl, ?_⟩
    simp only [budget, gap, Nat.cast_zero, zero_mul, neg_zero, exp_zero, one_mul]
    exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))

end Inequality.Weighted
