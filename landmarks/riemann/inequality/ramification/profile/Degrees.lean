import AllCaps

noncomputable section
namespace Inequality.Divisibility.Minors.Profile
open Matrix Adic Finset

variable {n : ℕ} {I : Type} {v : Adic.Place} {x : I → Vec n}
    {s : Fin n → Fin n ⊕ I} {cap : ℝ}

def degree (s : Fin n → Fin n ⊕ I) : ℕ := n - (slots s).card

theorem cost (s : Fin n → Fin n ⊕ I) (price : ℝ) :
    (∏ j, weight price (s j)) = price ^ degree s := by
  have card : ((slots s)ᶜ : Finset (Fin n)).card = degree s := by
    simp [Finset.card_compl, degree]
  rw [← card, ← prod_const]
  have complement : (slots s)ᶜ = univ.filter (fun i => (s i).isRight) := by
    ext i
    simp only [mem_compl, in_slots, mem_filter, mem_univ, true_and]
    cases s i <;> simp
  rw [complement, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  cases s i <;> rfl

def attained (v : Adic.Place) (x : I → Vec n) (s : Fin n → Fin n ⊕ I) : Prop :=
  ∃ price : ℝ, 0 < price ∧ Pivot v (augment x) (weight price) s

theorem advance {t : Fin n → Fin n ⊕ I} (step : Greedy v x s t) (old : attained v x s) :
    degree t = degree s + 1 ∧ attained v x t := by
  obtain ⟨i, hi, a, rfl, pos, best⟩ := step
  have count := fewer i hi a
  have bound : (slots s).card ≤ n := by simpa using card_le_univ (slots s)
  obtain ⟨_, _, p⟩ := old
  refine ⟨?_, _, pos, switch (lower p pos (critical p i hi a) best) pos i hi a rfl⟩
  unfold degree
  omega

theorem at_index (s : Fin n → Fin n ⊕ I) (tail : List (Fin n → Fin n ⊕ I))
    (chain : List.IsChain (Greedy v x) (s :: tail)) (first : attained v x s)
    (k : ℕ) (hk : k < (s :: tail).length) :
    degree (s :: tail)[k] = degree s + k ∧ attained v x (s :: tail)[k] := by
  induction tail generalizing s k with
  | nil =>
    have : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    subst k
    exact ⟨rfl, first⟩
  | cons t rest ih =>
    cases k with
    | zero => exact ⟨rfl, first⟩
    | succ k =>
      obtain ⟨step, next⟩ := List.isChain_cons_cons.mp chain
      obtain ⟨d, p⟩ := advance step first
      obtain ⟨e, q⟩ := ih t next p k (Nat.lt_of_succ_lt_succ hk)
      exact ⟨e.trans (by rw [d]; omega), q⟩

def magnitude (v : Adic.Place) (x : I → Vec n) (s : Fin n → Fin n ⊕ I) :=
  value v (select (augment x) s).det

theorem largest (p : attained v x s) (t : Fin n → Fin n ⊕ I)
    (same : degree t = degree s) : magnitude v x t ≤ magnitude v x s := by
  obtain ⟨r, pos, pivot⟩ := p
  have best := pivot.maximum (fun j => by cases j <;> first | exact one_pos | exact pos) t
  rw [cost, cost, same] at best
  exact le_of_mul_le_mul_right best (pow_pos pos _)

end Inequality.Divisibility.Minors.Profile
end
