import Representatives

namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

-- Finite congruence version of the local scaling condition. The other
-- chosen coordinates are trivial. No adelic support statement is used.
theorem scaling (i : Fin (size D)) :
    ∃ x : O D, x * star x - 1 ∈ modulus D ∧
      (∀ j, j ≠ i → x - 1 ∈ primeAt D j) ∧
      ∀ n : ℕ, x ^ n - 1 ∈ primeAt D i ↔ level D - 1 ∣ n := by
  let a := unit (residue D) (card D) i
  obtain ⟨x, norm, atPlace⟩ := Level.lift D (place (residue D) i a)
  refine ⟨x, norm, ?_, ?_⟩
  · intro j h
    rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, atPlace]
    change (((Pi.mulSingle i a : UnitsAt (residue D)) j).val) = _
    rw [Pi.mulSingle_eq_of_ne h]
    rfl
  · intro n
    have ord : orderOf a = level D - 1 := order _ _ _
    rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_pow, atPlace, ← ord,
      orderOf_dvd_iff_pow_eq_one]
    change (((Pi.mulSingle i a : UnitsAt (residue D)) i).val) ^ n = _ ↔ _
    rw [Pi.mulSingle_eq_same, ← Units.val_pow_eq_pow_val]
    exact ⟨fun h => Units.ext h, fun h => congrArg Units.val h⟩

end Quadratic.Level
