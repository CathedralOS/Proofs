namespace FactorControls

/-- The bound must be strict. At s = 0, the modulus-one character and N = 2
give a product with a single zero factor. -/
theorem boundary :
    ¬ (∀ {M N : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ}, 0 ≤ s.re →
       ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0) := by
  intro claimed
  apply claimed (N := 2) (1 : DirichletCharacter ℂ 1) (s := 0) (by simp)
  have h : ((2 : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [Nat.prime_two.primeFactors, Finset.prod_singleton, h, map_one]
  simp

/-- Dropping the inverse breaks the conclusion even with both bounds. -/
theorem needInverse :
    ¬ (∀ a b : ℝ, ‖a‖ ≤ 1 → 1 < ‖b‖ → 1 - a * b ≠ 0) := by
  intro claimed
  exact claimed (1/2) 2 (by norm_num) (by norm_num) (by norm_num)

end FactorControls

#print axioms FactorControls.boundary
#print axioms FactorControls.needInverse

-- Inspect bodies, so an unused declaration or an identical restatement
-- cannot pass as use of the translated proof.
open Lean in
run_cmd do
  for (source, dependency) in [
      (``Reflection.strip, ``Reflection.factors),
      (``Reflection.strip, ``Transported.reflect_zero),
      (``Reflection.factors, ``Reflection.finiteProduct),
      (``Reflection.finiteProduct, ``Transported.product_nonzero),
      (``Transported.product_nonzero, ``Transported.factor),
      (``Transported.product_nonzero, ``Transported.at_index),
      (``Transported.product_nonzero, ``Transported.impossible),
      (``Transported.impossible, ``Transported.separate),
      (``Transported.impossible, ``Transported.cancel)] do
    let some body := (← getConstInfo source).value? (allowOpaque := true)
      | throwError "Missing body for {source}"
    unless body.getUsedConstantsAsSet.contains dependency do
      throwError "Missing proof dependency from {source} to {dependency}"
