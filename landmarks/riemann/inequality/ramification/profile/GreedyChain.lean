import CriticalRatio

noncomputable section
namespace Inequality.Divisibility.Minors.Profile
open Matrix Adic Finset

variable {n : ℕ} {I : Type} {v : Adic.Place} {x : I → Vec n}
    {s : Fin n → Fin n ⊕ I} {cap : ℝ}

/-- Replace a remaining coordinate using a largest absolute residual.
    Ties can be resolved arbitrarily. The rule is independent of the cap. -/
def Greedy (v : Adic.Place) (x : I → Vec n) (s t : Fin n → Fin n ⊕ I) : Prop :=
  ∃ i ∈ slots s, ∃ a, t = Function.update s i (.inr a) ∧ 0 < ratio v x s i a ∧
    ∀ j ∈ slots s, ∀ b, ratio v x s j b ≤ ratio v x s i a

theorem fewer (i : Fin n) (hi : i ∈ slots s) (a : I) :
    (slots (Function.update s i (.inr a))).card + 1 = (slots s).card := by
  have h : slots (Function.update s i (.inr a)) = (slots s).erase i := by
    ext j
    by_cases e : j = i <;> simp [slots, e]
  rw [h, card_erase_add_one hi]

variable [Finite I]

private theorem candidate (v : Adic.Place) (x : I → Vec n) (s : Fin n → Fin n ⊕ I) :
    (∀ i ∈ slots s, ∀ a, ratio v x s i a ≤ 0) ∨
      ∃ i ∈ slots s, ∃ a, 0 < ratio v x s i a ∧
        ∀ j ∈ slots s, ∀ b, ratio v x s j b ≤ ratio v x s i a := by
  classical
  let _ := Fintype.ofFinite I
  by_cases h : ∀ i ∈ slots s, ∀ a, ratio v x s i a ≤ 0
  · exact Or.inl h
  push Not at h
  obtain ⟨k, hk, c, hc⟩ := h
  obtain ⟨⟨i, a⟩, hi, best⟩ := exists_max_image (slots s ×ˢ (univ : Finset I))
    (fun p => ratio v x s p.1 p.2) ⟨(k, c), mem_product.mpr ⟨hk, mem_univ _⟩⟩
  exact Or.inr ⟨i, (mem_product.mp hi).1, a, hc.trans_le
    (best (k, c) (mem_product.mpr ⟨hk, mem_univ _⟩)), fun j hj b =>
      best (j, b) (mem_product.mpr ⟨hj, mem_univ _⟩)⟩

theorem descend (p : Pivot v (augment x) (weight cap) s) :
    ∃ tail : List (Fin n → Fin n ⊕ I), tail.length ≤ (slots s).card ∧ List.IsChain (Greedy v x) (s :: tail) ∧
      ∀ price, 0 < price → price ≤ cap →
        ∃ t ∈ s :: tail, Pivot v (augment x) (weight price) t := by
  induction size : (slots s).card using Nat.strong_induction_on generalizing s cap with
  | ind k ih =>
    rcases candidate v x s with none | ⟨i, hi, a, pos, best⟩
    · refine ⟨[], Nat.zero_le _, .singleton _, fun _ hp le =>
        ⟨s, List.mem_cons_self, lower p hp le ?_⟩⟩
      exact fun j hj b => (none j hj b).trans hp.le
    have le := critical p i hi a
    have tied := lower p pos le best
    let next := Function.update s i (Sum.inr a)
    have new : Pivot v (augment x) (weight (ratio v x s i a)) next :=
      switch tied pos i hi a rfl
    have drop : (slots next).card + 1 = k := (fewer i hi a).trans size
    obtain ⟨tail, len, chain, covers⟩ := ih _ (show (slots next).card < k from drop.le) new rfl
    refine ⟨next :: tail, ?_, List.isChain_cons_cons.mpr
      ⟨⟨i, hi, a, rfl, pos, best⟩, chain⟩, fun price hp small => ?_⟩
    · rw [List.length_cons, ← drop]
      exact Nat.succ_le_succ len
    rcases le_total price (ratio v x s i a) with lo | high
    · obtain ⟨t, ht, pivot⟩ := covers price hp lo
      exact ⟨t, List.mem_cons_of_mem _ ht, pivot⟩
    exact ⟨s, List.mem_cons_self, lower p hp small (fun j hj b => (best j hj b).trans high)⟩

end Inequality.Divisibility.Minors.Profile
end
