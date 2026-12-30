import LiftFraction

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

def coordinate (i : Fin (size D)) : ModN D →+* residue D i :=
  (Pi.evalRingHom (residue D) i).comp ((RingHom.fst _ _).comp (decompose D).toRingHom)

theorem residue_fraction (z : fractions D) (a b : O D) (h : z.val.val * b.val = a.val)
    (i : Fin (size D)) :
    (toResidues D z i).val * coordinate D i (modLevel D b) = coordinate D i (modLevel D a) := by
  have c := congrArg (coordinate D i) (reduce_eq D z a b h)
  rw [map_mul] at c
  exact c

theorem residue_iff (z : fractions D) (a b : O D) (h : z.val.val * b.val = a.val)
    (hb : IsUnit (modLevel D b)) (i : Fin (size D)) :
    toResidues D z i = 1 ↔ a - b ∈ primeAt D i := by
  have reg : IsUnit (coordinate D i (modLevel D b)) := hb.map (coordinate D i)
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change toResidues D z i = 1 ↔ coordinate D i (modLevel D a) = coordinate D i (modLevel D b)
  rw [← residue_fraction D z a b h i]
  constructor
  · intro e
    rw [e]
    exact one_mul _
  · intro e
    exact Units.ext (reg.mul_right_cancel (e.trans (one_mul _).symm))

def fractionQuotient :
    fractions D ⧸ (toResidues D).ker ≃* UnitsAt (residue D) :=
  QuotientGroup.quotientKerEquivOfSurjective _ (toResidues_surjective D)

-- An actual global norm-one element z = x / star x. Only its residues
-- at the chosen primes are prescribed.
theorem fraction_scaling (i : Fin (size D)) :
    ∃ (x : O D) (z : fractions D), IsUnit (modLevel D x) ∧
      IsUnit (modLevel D (star x)) ∧ z.val.val = x.val / star x.val ∧
      (∀ j, j ≠ i → x - star x ∈ primeAt D j) ∧
      ∀ n : ℕ, x ^ n - (star x) ^ n ∈ primeAt D i ↔ level D - 1 ∣ n := by
  let a := unit (residue D) (card D) i
  let v := place (residue D) i a
  obtain ⟨u, hu⟩ := (residueUnits D).surjective v
  obtain ⟨x, z, reg, reg', e, h⟩ := lift_fraction D u
  have hz : toResidues D z = v := (congrArg (residueUnits D) h).trans hu
  have eq : z.val.val * (star x).val = x.val := by
    rw [e]
    exact div_mul_cancel₀ _ (star_ne_zero.mpr (numerator_ne_zero D x reg))
  refine ⟨x, z, reg, reg', e, ?_, ?_⟩
  · intro j hj
    rw [← residue_iff D z x (star x) eq reg' j, hz]
    exact Pi.mulSingle_eq_of_ne hj _
  · intro n
    have hp : (z ^ n).val.val * ((star x) ^ n).val = (x ^ n).val := by
      change z.val.val ^ n * (star x).val ^ n = x.val ^ n
      rw [← mul_pow, eq]
    have ok : IsUnit (modLevel D ((star x) ^ n)) := by rw [map_pow]; exact reg'.pow n
    have ord : orderOf (toResidues D z i) = level D - 1 := by
      rw [hz]
      change orderOf ((Pi.mulSingle i a : UnitsAt (residue D)) i) = _
      rw [Pi.mulSingle_eq_same]
      exact order _ _ _
    rw [← residue_iff D (z ^ n) _ _ hp ok i, map_pow, Pi.pow_apply, ← ord,
      orderOf_dvd_iff_pow_eq_one]

end Quadratic.Level
end
