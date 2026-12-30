import RankBound
import ClassCut

noncomputable section
namespace Inequality.Ramification.Balanced
open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

open LinearMap Short

variable (M : AddSubgroup S) (actions : List (End ℂ S))

def Invariant : Prop := ∀ A ∈ actions, ∀ x ∈ M, A x ∈ M

theorem difference_mem (stable : Invariant M actions) {x : S} (mem : x ∈ M) :
    differences actions x ∈ M := by
  induction actions with
  | nil => simpa [differences] using mem
  | cons A rest ih =>
    have h := ih (fun B hb => stable B (List.mem_cons_of_mem _ hb))
    have step : differences (A :: rest) x = differences rest x - A (differences rest x) := by
      simp [differences]
    rw [step]
    exact M.sub_mem h (stable A (by simp) _ h)

theorem span_of_range (stable : Invariant M actions)
    (full : Submodule.span ℂ (M : Set S) = ⊤) :
    Submodule.span ℂ (part M (range (differences actions)) : Set S) =
      range (differences actions) := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (fun _ h => h.2)
  have eq := Submodule.map_span (differences actions) (M : Set S)
  rw [full, Submodule.map_top] at eq
  refine eq.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨difference_mem M actions stable hx, ⟨x, rfl⟩⟩

/-- A denominator-free primitive on a single cycle. -/
def cumulative (r : ℕ) (A : End ℂ S) := ∑ i ∈ Finset.range r, cycleSum i A

theorem cumulative_mem (r : ℕ) {A : End ℂ S} (stable : ∀ x ∈ M, A x ∈ M)
    {x : S} (mem : x ∈ M) : cumulative r A x ∈ M := by
  have iter (n : ℕ) : (A ^ n) x ∈ M := by
    induction n with
    | zero => simpa using mem
    | succ n ih => rw [pow_succ', mul_apply_eq_comp]; exact stable _ ih
  simp only [cumulative, cycleSum, LinearMap.sum_apply]
  exact M.sum_mem fun _ _ => M.sum_mem fun j _ => iter j

/-- On the intersection, the difference image contains the product of
    all cycle lengths times each integral vector. -/
theorem scaled_preimage (r : ℕ) (stable : Invariant M actions)
    (comm : ∀ A ∈ actions, ∀ B ∈ actions, Commute A B)
    {x : S} (mem : x ∈ M) (zero : ∀ A ∈ actions, cycleSum r A x = 0) :
    ∃ y ∈ M, differences actions y = (r ^ actions.length : ℕ) • x := by
  induction actions with
  | nil => exact ⟨x, mem, by simp [differences]⟩
  | cons A rest ih =>
    have next {B} (h : B ∈ rest) := List.mem_cons_of_mem A h
    have head : A ∈ A :: rest := by simp
    obtain ⟨y, hy, eq⟩ := ih (fun B hb => stable B (next hb))
      (fun B hb C hc => comm B (next hb) C (next hc)) (fun B hb => zero B (next hb))
    have commute : Commute (differences rest) A := by
      apply Commute.list_prod_left
      intro B hb
      obtain ⟨C, hc, rfl⟩ := List.mem_map.mp hb
      exact (Commute.one_left A).sub_left (comm C (next hc) A head)
    have swap : Commute (differences rest) (cumulative r A) :=
      Commute.sum_right _ _ _ fun _ _ =>
        Commute.sum_right _ _ _ fun j _ => commute.pow_right j
    have expand : (1 - A) * cumulative r A = r • (1 : End ℂ S) - cycleSum r A := by
      rw [cumulative, Finset.mul_sum]
      simp only [cycleSum, mul_neg_geom_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range]
    refine ⟨_, cumulative_mem M r (stable A head) hy, ?_⟩
    rw [show differences (A :: rest) = (1 - A) * differences rest by simp [differences],
      mul_apply_eq_comp, ← mul_apply_eq_comp (differences rest), swap.eq, mul_apply_eq_comp, eq,
      ← mul_apply_eq_comp, expand, LinearMap.sub_apply,
      map_nsmul (cycleSum r A), zero A head, smul_zero,
      sub_zero, LinearMap.smul_apply, one_apply_eq_self, smul_smul, List.length_cons, pow_succ']

end Inequality.Ramification.Balanced
end
