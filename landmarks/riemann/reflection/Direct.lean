/- The common definitions and Transported.reflect_zero come from
   the joint comparison. Only this adapter differs between the routes. -/
namespace Direct

open Complex DirichletCharacter

/-- A vanishing Euler factor would force the character value's norm above one. -/
theorem factors {M N : ℕ} (ψ : DirichletCharacter ℂ M) {s : ℂ} (hs : 0 < s.re) :
    ∏ p ∈ N.primeFactors, (1 - ψ p * (p : ℂ) ^ (-s)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp h => ?_
  have prime := Nat.prime_of_mem_primeFactors hp
  have nonzero : (p : ℂ) ^ s ≠ 0 := by simp [prime.ne_zero]
  have coincide := (mul_inv_eq_one₀ nonzero).mp
    ((congrArg (ψ p * ·) (cpow_neg (p : ℂ) s)).symm.trans (sub_eq_zero.mp h).symm)
  have large : 1 < (p : ℝ) ^ s.re := Real.one_lt_rpow (by exact_mod_cast prime.one_lt) hs
  exact large.not_ge (((congrArg norm coincide).trans (norm_natCast_cpow_of_pos prime.pos s)).symm.le.trans
    (ψ.norm_le_one p))

/-- Share completion and both bounds for all primitive characters. -/
theorem line (h : DirichletLNonvanishingRightOfHalf)
    {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (prim : ψ.IsPrimitive)
    {s : ℂ} (s0 : s ≠ 0) (s1 : s ≠ 1) (good : ψ.gammaFactor s ≠ 0)
    {Z : Prop} (descend : Z → LFunction ψ s = 0) (hz : Z) : s.re = 1 / 2 := by
  have inv : IsPrimitive ψ⁻¹ := (conductor_inv ψ).trans prim
  refine Transported.reflect_zero Z (LFunction ψ s = 0)
    (completedLFunction ψ s = 0) (completedLFunction ψ⁻¹ (1 - s) = 0)
    (LFunction ψ⁻¹ (1 - s) = 0) (s.re ≤ 1 / 2) (1 - s.re ≤ 1 / 2) _
    descend ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro z
    exact (div_eq_zero_iff.mp
      ((LFunction_eq_completed_div_gammaFactor ψ s (.inl s0)).symm.trans z)).resolve_right good
  · intro z
    have back : completedLFunction (ψ⁻¹)⁻¹ s = 0 :=
      (congrArg (completedLFunction · s) (inv_inv ψ)).trans z
    exact (inv.completedLFunction_one_sub s).trans (mul_eq_zero_of_right _ back)
  · intro z
    exact (LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr s1.symm))).trans
      (div_eq_zero_iff.mpr (.inl z))
  · exact fun z => le_of_not_gt fun gt => h M ψ s gt (.inr s1) z
  · exact fun z => le_of_not_gt fun gt => h M ψ⁻¹ (1 - s) gt (.inr (by simpa using s0)) z
  · exact fun upper lower =>
      le_antisymm upper ((sub_half (1 : ℝ)).symm.le.trans (sub_le_comm.mp lower))

/-- Remove the extra Euler factors only once, on entry to the primitive case. -/
theorem strip (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine := by
  intro N _ χ s pos lt hz
  have s1 : s ≠ 1 := fun e => lt.ne (congrArg re e)
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine line h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (fun e => pos.ne' (congrArg re e)) s1 ?_ ?_ hz
  · unfold gammaFactor
    split
    · exact Gammaℝ_ne_zero_of_re_pos pos
    · exact Gammaℝ_ne_zero_of_re_pos (add_pos pos one_pos)
  · intro z
    rw [← χ.changeLevel_primitiveCharacter, LFunction_changeLevel _ _ (.inr s1)] at z
    exact (mul_eq_zero_iff_right (factors χ.primitiveCharacter pos)).mp z

/-- At modulus one the nontrivial-zero assumptions discharge all exceptions. -/
theorem zeta (h : DirichletLNonvanishingRightOfHalf) : RiemannHypothesis := by
  intro s hz nt s1
  have s0 : s ≠ 0 := by
    rintro rfl
    exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) two_ne_zero (riemannZeta_zero.symm.trans hz)
  refine line h (1 : DirichletCharacter ℂ 1) isPrimitive_one_level_one
    s0 s1 ?_ (fun z => (congrFun LFunction_modOne_eq s).trans z) hz
  rw [even_one.gammaFactor_def]
  intro bad
  obtain ⟨_ | n, e⟩ := Gammaℝ_eq_zero_iff.mp bad
  · exact s0 (by simpa using e)
  · exact nt ⟨n, by rwa [Nat.cast_succ, ← neg_mul] at e⟩

end Direct
