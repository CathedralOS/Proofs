namespace New
open Nat

/-- If the residue formed from the total analytic order is zero away from
both poles of the denominator, every entire L-function is nonzero there. -/
lemma nonzero_of_residue {q : ℕ} [NeZero q] {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1)
    (residue : (∑ χ : DirichletCharacter ℂ q, analyticOrderNatAt (entireL χ) s : ℕ) /
      (φ q : ℂ) / (s * (1 - s)) = 0) (ψ : DirichletCharacter ℂ q) :
    entireL ψ s ≠ 0 := by
  let order := fun χ : DirichletCharacter ℂ q => analyticOrderNatAt (entireL χ) s
  have bound (χ : DirichletCharacter ℂ q) : order χ ≤ ∑ ξ, order ξ :=
    Finset.single_le_sum (f := order) (fun _ _ => Nat.zero_le _) (Finset.mem_univ χ)
  exact Transported.detect ℂ ℕ (DirichletCharacter ℂ q)
    0 1 (· * ·) (· / ·) (· - ·) Eq (· ≠ 0)
    (fun _ _ _ => Eq.trans) (fun _ _ z => congrArg (· * z))
    (fun x _ hy => (div_mul_cancel₀ x hy).symm) zero_mul (fun _ _ => mul_ne_zero)
    0 Eq (· ≤ ·) Nat.zero_le (fun _ _ => le_antisymm) (fun _ _ _ h e => h.trans_eq e)
    Nat.cast (fun _ => Nat.cast_eq_zero.mp)
    order (fun f => ∑ χ, f χ) bound (fun χ => entireL χ s)
    (fun χ => (analyticOrderNatAt_entireL_eq_zero_iff χ s).mp)
    (φ q) s (by exact_mod_cast NeZero.ne (φ q)) h0 (sub_ne_zero.mpr h1.symm) residue ψ

end New
