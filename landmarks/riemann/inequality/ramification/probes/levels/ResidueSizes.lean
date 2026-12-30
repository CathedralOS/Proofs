import RowSelection
import IntegralProbes

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic

variable (v : Adic.Place)

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

private theorem compare_small (x y : ℂ) {b : ℝ} (hx : b ≤ value v x)
    (small : value v (x - y) < b) : value v x ≤ value v y := by
  have bound : value v x ≤ max (value v (x - y)) (value v y) := by
    have h := PadicAlgCl.isNonarchimedean v.below (v.iso (x - y)) (v.iso y)
    rw [← map_add, sub_add_cancel] at h
    exact h
  exact (le_max_iff.mp bound).resolve_left (small.trans_le hx).not_ge

variable {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
    (ι : R →+* ℂ) (integral : ∀ x, value v (ι x) ≤ 1)

include integral in
/-- At positive resolution only finitely many distinct nonzero sizes
    occur. A sufficiently fine residue class determines the size. -/
theorem finite_above {b : ℝ} (pos : 0 < b) :
    {y | b ≤ y ∧ ∃ x, value v (ι x) = y}.Finite := by
  classical
  have big : 1 < (prime v : ℝ) := by exact_mod_cast v.below.property.one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one pos (inv_lt_one_of_one_lt₀ big)
  let p := (prime v : R) ^ k
  let J := Ideal.span ({p} : Set R)
  have ne : p ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.below.property.ne_zero)
  have fin : Finite (R ⧸ J) :=
    Ring.HasFiniteQuotients.finiteQuotient (mt Ideal.span_singleton_eq_bot.mp ne)
  have near (x y : R) (eq : Ideal.Quotient.mk J x = Ideal.Quotient.mk J y) :
      value v (ι x - ι y) < b := by
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp eq)
    rw [← map_sub, ha, map_mul, map_mul]
    have hs : value v (ι p) < b := by
      unfold p
      rw [map_pow, map_natCast, map_pow, here]
      exact hk
    exact (mul_le_of_le_one_right (nonneg v _) (integral a)).trans_lt hs
  let S := {y | b ≤ y ∧ ∃ x, value v (ι x) = y}
  let rep (y : S) := y.property.2.choose
  have eq (y : S) : value v (ι (rep y)) = y.val := y.property.2.choose_spec
  have order (a c : S) (e : Ideal.Quotient.mk J (rep a) = Ideal.Quotient.mk J (rep c)) :
      a.val ≤ c.val := by
    rw [← eq a, ← eq c]
    exact compare_small v _ _ (a.property.1.trans_eq (eq a).symm) (near _ _ e)
  exact Set.finite_coe_iff.mp (Finite.of_injective (fun y : S => Ideal.Quotient.mk J (rep y))
    (fun a c h => Subtype.ext (le_antisymm (order a c h) (order c a h.symm))))

end Inequality.Divisibility.Minors
end
