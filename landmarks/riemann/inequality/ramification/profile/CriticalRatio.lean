import SweepWitness

noncomputable section
namespace Inequality.Divisibility.Minors.Profile
open Matrix Adic Finset

variable {n : ℕ} {I : Type} {v : Adic.Place} {x : I → Vec n}
    {s : Fin n → Fin n ⊕ I} {cap : ℝ}

/-- A slot still occupied by a coordinate vector can take a new probe. -/
def slots (s : Fin n → Fin n ⊕ I) : Finset (Fin n) :=
  univ.filter fun i => (s i).isLeft

theorem in_slots (i : Fin n) : i ∈ slots s ↔ (s i).isLeft := by
  simp [slots]

def ratio (v : Adic.Place) (x : I → Vec n) (s : Fin n → Fin n ⊕ I)
    (i : Fin n) (a : I) : ℝ :=
  value v ((select (augment x) s).updateCol i (x a)).det / value v (select (augment x) s).det

theorem critical (p : Pivot v (augment x) (weight cap) s) (i : Fin n)
    (hi : i ∈ slots s) (a : I) : ratio v x s i a ≤ cap := by
  apply (div_le_iff₀ p.positive).mpr
  have h := p.exchange i (.inr a)
  have cost : weight cap (s i) = 1 := by
    have := (in_slots i).mp hi
    cases e : s i
    · rfl
    · simp [e] at this
  rw [cost, mul_one] at h
  rw [mul_comm cap]
  exact h

/-- When the price drops, only a coordinate-to-probe replacement
    can break an earlier local optimality inequality. -/
theorem lower (p : Pivot v (augment x) (weight cap) s) {price : ℝ}
    (pos : 0 < price) (drop : price ≤ cap)
    (safe : ∀ i ∈ slots s, ∀ a, ratio v x s i a ≤ price) :
    Pivot v (augment x) (weight price) s := by
  refine ⟨p.positive, fun i b => ?_⟩
  have old := p.exchange i b
  cases e : s i <;> rw [e] at old <;> cases b
  · exact old
  · rename_i _ a
    change value v ((select (augment x) s).updateCol i (x a)).det * 1 ≤
      value v (select (augment x) s).det * price
    rw [mul_one, mul_comm _ price]
    exact (div_le_iff₀ p.positive).mp (safe i (by simp [slots, e]) a)
  · exact (mul_le_mul_of_nonneg_left drop (nonneg v _)).trans old
  · exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_right old (pos.trans_le drop)) pos.le

/-- At the critical ratio the two bases tie. The new row settles
    by equality. Every other row retains its bound by ultrametricity. -/
theorem switch (p : Pivot v (augment x) (weight cap) s)
    (pos : 0 < cap) (i : Fin n) (hi : i ∈ slots s) (a : I)
    (tie : ratio v x s i a = cap) :
    Pivot v (augment x) (weight cap) (Function.update s i (.inr a)) := by
  let t := Function.update s i (Sum.inr a)
  have eq : value v (select (augment x) t).det = cap * value v (select (augment x) s).det := by
    unfold t
    rw [← replace]
    exact (div_eq_iff p.positive.ne').mp tie
  have next : 0 < value v (select (augment x) t).det := eq.symm ▸ mul_pos pos p.positive
  have cost : weight cap (s i) = 1 := by
    have := (in_slots i).mp hi
    cases e : s i
    · rfl
    · simp [e] at this
  have chosen : Settled v (augment x) (weight cap) t i := by
    refine (settled_iff next).mpr fun b => ?_
    have old := p.exchange i b
    rw [cost, mul_one] at old
    rw [replace] at old
    rw [eq, replace]
    unfold t
    rw [Function.update_idem, Function.update_self, mul_assoc]
    exact (mul_comm _ cap).le.trans (mul_le_mul_of_nonneg_left old pos.le)
  refine ⟨next, fun j => (settled_iff next).mp ?_⟩
  by_cases same : j = i
  · exact same.symm ▸ chosen
  have prior : Settled v (augment x) (weight cap) s j := (settled_iff p.positive).mpr (p.exchange j)
  exact prior.preserve (fun b => by cases b <;> first | exact one_pos | exact pos)
    p.positive same _ next chosen

end Inequality.Divisibility.Minors.Profile
end
