import ProbeColumns

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Finset Adic

variable {n : ℕ} {I : Type} (v : Adic.Place)

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

private theorem sum_bound {b : ℝ} (hb : 0 ≤ b) (s : Finset I) (f : I → ℂ)
    (h : ∀ i, value v (f i) ≤ b) : value v (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert i s hi ih =>
    rw [sum_insert hi]
    change ‖v.iso (_ + _)‖ ≤ _
    rw [map_add]
    exact (PadicAlgCl.isNonarchimedean v.below _ _).trans (max_le (h i) ih)

/-- The nonarchimedean determinant bound has no factorial loss. -/
theorem det_bound (M : Matrix (Fin n) (Fin n) ℂ) (b : Fin n → ℝ)
    (hb : ∀ j, 0 ≤ b j) (h : ∀ i j, value v (M i j) ≤ b j) :
    value v M.det ≤ ∏ j, b j := by
  rw [det_apply]
  apply sum_bound v (prod_nonneg fun j _ => hb j)
  intro σ
  have term : value v (∏ j, M (σ j) j) ≤ ∏ j, b j := by
    rw [map_prod]
    exact Finset.prod_le_prod₀ (fun j _ => nonneg v _) (fun j _ => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e
  · rwa [e, one_smul]
  · rw [e, Units.neg_smul, one_smul]
    change ‖v.iso (-_)‖ ≤ _
    rw [map_neg, norm_neg]
    exact term

/-- Test any number of columns, even from an infinite family of probes. -/
theorem necessary {z : integers v} {b : ℝ} {x : I → Vec n} (hb : 0 ≤ b)
    (h : Fits v z b x) : Bound v z b x := by
  obtain ⟨A, cost, good⟩ := h
  have cols (a : Fin n ⊕ I) (i) :
      value v ((lift v A *ᵥ augment x a) i) ≤ weight b a := by
    cases a with
    | inl j =>
      rw [coordinate]
      exact (A i j).property
    | inr j => exact good j i
  intro s
  let M := select (augment x) s
  rw [map_mul]
  have lo := (divides_iff v _ _).mp cost
  rw [← lift_det] at lo
  refine (mul_le_mul_of_nonneg_right lo (nonneg v _)).trans ?_
  rw [← map_mul, ← det_mul]
  exact det_bound v (lift v A * M) (fun j => weight b (s j))
    (fun j => by cases s j <;> first | exact zero_le_one | exact hb)
    (fun i j => cols (s j) i)

end Inequality.Divisibility.Minors
end
