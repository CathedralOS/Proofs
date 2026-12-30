import UniformDenominator
import QuotientSize

namespace Inequality.Ramification.Denominators
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ} {D : @Data P (Quadratic.fields cutoff)}
    {H : Type} [Group H] {G : FiniteGroup D H} {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    {r : O D}

noncomputable def capacity (D : @Data P (Quadratic.fields cutoff)) (r : O D) : ℕ :=
  Ideal.absNorm (Ideal.span {modulus r (scale D * n D)}) ^ (width D ^ 2)

theorem Representatives.count (R : Representatives G hl r) (hr : r ≠ 0) :
    Nat.card (Classes G hl) ≤ capacity D r := by
  have := Representatives.finiteEntries hr
  refine (Nat.card_le_card_of_injective _ (R.separates hr)).trans_eq ?_
  unfold Representatives.Entries capacity
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, card_quotient (E D) (Representatives.nonzero hr),
    ← pow_mul, sq]

theorem count (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) {m : ℕ} (hm : 0 < m)
    (h : Uniform D m) : Nat.card (standardLevel D hl).Points ≤ capacity D (m : O D) :=
  (representatives D hl h).count (Nat.cast_ne_zero.mpr hm.ne')

/-- One power of the denominator can lose a nonintegral defect.
    For X = 2, Y = -1, both matrices and both inverses clear at 2.
    Their cleared entries agree mod 6, yet the relative defect
    X⁻¹ Y - 1 is not divisible by 3 in the integers. -/
theorem one_power_fails :
    (6 : ℤ) ∣ 2 * (2 - (-1)) ∧ ¬ (12 : ℤ) ∣ 2 * (2 - (-1)) ∧
      ¬ ∃ z : ℤ, (2 : ℚ)⁻¹ * (-1) - 1 = 3 * z := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨z, eq⟩
  have h : 2 * (z : ℚ) = -1 := by linarith
  have hz : 2 * z = -1 := by exact_mod_cast h
  omega

end Inequality.Ramification.Denominators
