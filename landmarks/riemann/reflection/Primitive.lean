import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace Reflection

open Complex DirichletCharacter

/-- We only need the Euler factors in the positive half-plane. -/
theorem factors {M N : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp h => ?_
  have prime := Nat.prime_of_mem_primeFactors hp
  have e : ψ p = (p : ℂ) ^ s := by
    rwa [sub_eq_zero, cpow_neg, eq_comm, mul_inv_eq_one₀ (by simp [prime.ne_zero])] at h
  have bound := ψ.norm_le_one p
  rw [e, norm_natCast_cpow_of_pos prime.pos] at bound
  exact (not_lt_of_ge bound) (Real.one_lt_rpow (by exact_mod_cast prime.one_lt) hs)

/-- Right-half-plane nonvanishing restricted to primitive characters in
the strip. This remains a hypothesis, including at modulus one. -/
def PrimitiveBound : Prop :=
  ∀ {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive →
    ∀ (s : ℂ), 1 / 2 < s.re → s.re < 1 → LFunction ψ s ≠ 0

theorem strip (h : PrimitiveBound) {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (s : ℂ) (pos : 0 < s.re) (lt : s.re < 1) (hz : LFunction χ s = 0) : s.re = 1 / 2 := by
  let ψ := χ.primitiveCharacter
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have prim : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have inv : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  have s0 : s ≠ 0 := fun e => pos.ne' (by rw [e, zero_re])
  have s1 : s ≠ 1 := fun e => lt.ne (by rw [e, one_re])
  refine Transported.reflect_zero (LFunction χ s = 0) (LFunction ψ s = 0)
    (completedLFunction ψ s = 0) (completedLFunction ψ⁻¹ (1 - s) = 0)
    (LFunction ψ⁻¹ (1 - s) = 0) (s.re ≤ 1 / 2) ((1 - s).re ≤ 1 / 2) _
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro z
    rw [← χ.changeLevel_primitiveCharacter, LFunction_changeLevel _ _ (.inr s1)] at z
    exact (mul_eq_zero_iff_right (factors ψ pos)).mp z
  · intro z
    have good : ψ.gammaFactor s ≠ 0 := by
      unfold gammaFactor
      split
      · exact Gammaℝ_ne_zero_of_re_pos pos
      · apply Gammaℝ_ne_zero_of_re_pos
        rw [add_re, one_re]
        exact add_pos pos one_pos
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl s0)] at z
    exact (div_eq_zero_iff.mp z).resolve_right good
  · intro z
    simp [inv.completedLFunction_one_sub, z]
  · intro z
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr s1.symm)), z, zero_div]
  · exact fun z => le_of_not_gt fun gt => h ψ prim s gt lt z
  · intro z
    apply le_of_not_gt
    intro gt
    exact h ψ⁻¹ inv (1 - s) gt (by
      rw [sub_re, one_re]
      exact sub_lt_self _ pos) z
  · intro upper lower
    rw [sub_re, one_re] at lower
    exact le_antisymm upper (by linarith)

end Reflection

#print axioms Reflection.strip
