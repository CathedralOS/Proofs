/- Check the exact interfaces used by the concrete proof. -/
example : New.OneSided → New.ZeroCriterion → Reflection.PrimitiveBound :=
  Criterion.primitive

namespace Criterion

/-- Replacing the one-half saving with one-third gives a different exponent
for every choice of β, including those in the open strip. -/
theorem wrongExponent (β : ℝ) : -1 / 3 + (β - 1 / 2) ≠ β - 1 := by
  linarith

/-- The class of primes d differs from the class 1 used for the summands n.
At q = 1 a prime in the required class is 9239 itself. -/
theorem wrongClass : Nat.Prime 9239 ∧ (9239 ≡ 18480 / 2 - 1 [MOD 18480]) ∧
    ¬ (9239 ≡ 1 [MOD 18480]) := by
  norm_num [Nat.ModEq]
  rw [Nat.prime_def_minFac]
  decide +kernel

/-- A closed upper strip bound cannot supply the pole exclusion. -/
theorem pole : ¬ (∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 1 → s ≠ 1) := by
  intro h
  exact h 1 (by norm_num) (by norm_num) rfl

end Criterion
