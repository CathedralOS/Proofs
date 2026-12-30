/- shared.py supplies the common statements, the translated Omega proofs
   and the previously measured proof at the conductor. -/
namespace Shared

open Complex DirichletCharacter

private theorem nonzero {s : ℂ} (hz : riemannZeta s = 0) : s ≠ 0 := by
  rintro rfl
  rw [riemannZeta_zero] at hz
  exact div_ne_zero (neg_ne_zero.mpr one_ne_zero) two_ne_zero hz

private theorem regular {s : ℂ} (s0 : s ≠ 0)
    (nt : ¬∃ n : ℕ, s = -2 * (n + 1)) : Gammaℝ s ≠ 0 := by
  intro bad
  obtain ⟨_ | n, e⟩ := Gammaℝ_eq_zero_iff.mp bad
  · exact s0 (by simpa using e)
  · exact nt ⟨n, by rwa [Nat.cast_succ, ← neg_mul] at e⟩

private theorem modOne {s : ℂ} (z : riemannZeta s = 0) :
    LFunction (1 : DirichletCharacter ℂ 1) s = 0 := by
  rwa [LFunction_modOne_eq]

/-- Use the common hypothesis only on Re z ≥ 1. Reflect a left-hand zero
there and then specialize the already established strip theorem. -/
theorem viaStrip (h : DirichletLNonvanishingRightOfHalf) (strip : DirichletLZerosOnLine) :
    RiemannHypothesis := by
  intro s zero nt s1
  have s0 := nonzero zero
  have right (z : ℂ) (z1 : z ≠ 1) (ge : 1 ≤ z.re) (hz : riemannZeta z = 0) : False :=
    h 1 1 z (lt_of_lt_of_le (half_lt_self one_pos) ge) (.inr z1) (modOne hz)
  refine Transported.from_strip ℂ (DirichletCharacter ℂ 1) False 1
    (fun z => riemannZeta z = 0 ∧ z ≠ 0 ∧ z ≠ 1) (fun z => Gammaℝ z = 0)
    (fun z => z.re ≤ 0) (fun z => 1 ≤ z.re)
    (fun χ z => LFunction χ z = 0) (fun z => z.re = 1 / 2)
    ?_ (fun z hz ge => right z hz.2.2 ge hz.1) (fun _ hz => modOne hz.1)
    (fun χ z lo hi => strip 1 χ z (lt_of_not_ge lo) (lt_of_not_ge hi))
    s ⟨zero, s0, s1⟩ (regular s0 nt)
  rintro z ⟨hz, z0, z1⟩ lo
  rw [riemannZeta_def_of_ne_zero z0] at hz
  refine (div_eq_zero_iff.mp hz).resolve_left fun complete =>
    right (1 - z) (by simpa using z0) ?_ ?_
  · rw [sub_re, one_re]
    exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right lo)
  · rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr z1.symm),
        completedRiemannZeta_one_sub, complete, zero_div]

/-- Share the argument for a zero in the strip by weakening the geometric
conditions to exactly what completion and reflection require. -/
theorem line (h : DirichletLNonvanishingRightOfHalf)
    {M : ℕ} [NeZero M] (ψ : DirichletCharacter ℂ M) (prim : ψ.IsPrimitive)
    {s : ℂ} (s0 : s ≠ 0) (s1 : s ≠ 1) (good : ψ.gammaFactor s ≠ 0)
    {Z : Prop} (descend : Z → LFunction ψ s = 0) (hz : Z) : s.re = 1 / 2 := by
  have inv : IsPrimitive ψ⁻¹ := by rwa [isPrimitive_def, conductor_inv, ← isPrimitive_def]
  refine Transported.reflect_zero Z (LFunction ψ s = 0)
    (completedLFunction ψ s = 0) (completedLFunction ψ⁻¹ (1 - s) = 0)
    (LFunction ψ⁻¹ (1 - s) = 0) (s.re ≤ 1 / 2) ((1 - s).re ≤ 1 / 2) _
    descend ?_ ?_ ?_ ?_ ?_ ?_ hz
  · intro z
    rw [LFunction_eq_completed_div_gammaFactor ψ s (.inl s0)] at z
    exact (div_eq_zero_iff.mp z).resolve_right good
  · intro z
    simp [inv.completedLFunction_one_sub, z]
  · intro z
    rw [LFunction_eq_completed_div_gammaFactor _ _ (.inl (sub_ne_zero.mpr s1.symm)), z, zero_div]
  · exact fun z => le_of_not_gt fun gt => h M ψ s gt (.inr s1) z
  · exact fun z => le_of_not_gt fun gt => h M ψ⁻¹ (1 - s) gt (.inr (by simpa using s0)) z
  · intro upper lower
    rw [sub_re, one_re, sub_le_comm, sub_half] at lower
    exact le_antisymm upper lower

theorem strip (h : DirichletLNonvanishingRightOfHalf) : DirichletLZerosOnLine := by
  intro N _ χ s pos lt hz
  have s1 : s ≠ 1 := fun e => lt.ne (by rw [e, one_re])
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  refine line h χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
    (fun e => pos.ne' (by rw [e, zero_re])) s1 ?_ ?_ hz
  · unfold gammaFactor
    split
    · exact Gammaℝ_ne_zero_of_re_pos pos
    · apply Gammaℝ_ne_zero_of_re_pos
      rw [add_re, one_re]
      exact add_pos pos one_pos
  · intro z
    rw [← χ.changeLevel_primitiveCharacter, LFunction_changeLevel _ _ (.inr s1)] at z
    exact (mul_eq_zero_iff_right (Reflection.factors χ.primitiveCharacter pos)).mp z

theorem zeta (h : DirichletLNonvanishingRightOfHalf) : RiemannHypothesis := by
  intro s hz nt s1
  have s0 := nonzero hz
  refine line h (1 : DirichletCharacter ℂ 1) isPrimitive_one_level_one
    s0 s1 ?_ modOne hz
  rw [even_one.gammaFactor_def]
  exact regular s0 nt

end Shared
