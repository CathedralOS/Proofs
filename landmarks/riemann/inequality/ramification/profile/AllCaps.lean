import GreedyChain

noncomputable section
namespace Inequality.Divisibility.Minors.Profile
open Matrix Adic Finset

variable {n : ℕ} {I : Type} {v : Adic.Place} {x : I → Vec n}
    {s : Fin n → Fin n ⊕ I} {cap : ℝ}

variable [Finite I]

theorem coordinate_top (v : Adic.Place) (x : I → Vec n) :
    ∃ top : ℝ, 0 < top ∧
      ∀ r, top ≤ r → Pivot v (augment x) (weight r) Sum.inl := by
  obtain ⟨b, hb⟩ := (Set.finite_range (fun p : Fin n × I => value v (x p.2 p.1))).bddAbove
  have pos : 0 < value v (select (augment x) Sum.inl).det := by
    rw [select_identity, det_one, map_one]
    exact one_pos
  refine ⟨max 1 b, lt_of_lt_of_le one_pos (le_max_left _ _), fun r hr =>
    ⟨pos, fun i => (settled_iff pos).mp ?_⟩⟩
  intro a
  rw [select_identity, inv_one, one_mulVec]
  cases a with
  | inl j =>
    change value v ((1 : Matrix (Fin n) (Fin n) ℂ) j i) * 1 ≤ 1
    by_cases e : j = i <;> simp [Matrix.one_apply, e]
  | inr j =>
    change value v (x j i) * 1 ≤ r
    rw [mul_one]
    exact le_trans (hb ⟨(i, j), rfl⟩) ((le_max_right _ _).trans hr)

/-- A single nested list covers every positive threshold. Start at
    the coordinate basis, replacing at most n slots, one per step. -/
theorem all_caps (v : Adic.Place) (x : I → Vec n) :
    ∃ tail : List (Fin n → Fin n ⊕ I), tail.length ≤ n ∧
      List.IsChain (Greedy v x) (Sum.inl :: tail) ∧
      ∀ r, 0 < r → ∃ s ∈ Sum.inl :: tail, Pivot v (augment x) (weight r) s := by
  obtain ⟨top, _, base⟩ := coordinate_top v x
  obtain ⟨tail, len, chain, covers⟩ := descend (base top le_rfl)
  refine ⟨tail, len.trans (by simp [slots]), chain, fun r pos => ?_⟩
  rcases le_total r top with lo | hi
  · exact covers r pos lo
  exact ⟨Sum.inl, List.mem_cons_self, base r hi⟩

/-- All clearing problems for this family reduce to the same list of
    at most n+1 scalars, regardless of the multiplier and threshold. -/
theorem budgets (v : Adic.Place) (x : I → Vec n) :
    ∃ tail : List (Fin n → Fin n ⊕ I), tail.length ≤ n ∧
      List.IsChain (Greedy v x) (Sum.inl :: tail) ∧
      ∀ z : integers v, ∀ r : ℝ, 0 < r →
        (Fits v z r x ↔ ∀ s ∈ Sum.inl :: tail,
          value v ((z : ℂ) * (select (augment x) s).det) ≤ ∏ j, weight r (s j)) := by
  obtain ⟨tail, len, chain, covers⟩ := all_caps v x
  refine ⟨tail, len, chain, fun z r pos => ?_⟩
  rw [criterion v pos]
  constructor
  · exact fun bound s _ => bound s
  · intro paid
    obtain ⟨s, hs, pivot⟩ := covers r pos
    exact (exchange_iff pos).mp ⟨s, pivot, paid s hs⟩

end Inequality.Divisibility.Minors.Profile
end
