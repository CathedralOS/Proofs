import ResidueUnits

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

abbrev modLevel : O D →+* ModN D := Ideal.Quotient.mk (modulus D)

-- No reduction homomorphism out of the entire field is implied.
-- Both entries of the displayed ratio must be units at this level.
def fractions : Subgroup (E D)ˣ where
  carrier := {z | z.val * star z.val = 1 ∧
    ∃ x y : O D, IsUnit (modLevel D x) ∧ IsUnit (modLevel D y) ∧ z.val * y.val = x.val}
  one_mem' := ⟨by simp, 1, 1, by simp⟩
  mul_mem' := by
    rintro a b ⟨ha, x, y, hx, hy, hxy⟩ ⟨hb, u, v, hu, hv, huv⟩
    refine ⟨?_, x * u, y * v, by rw [map_mul]; exact hx.mul hu,
      by rw [map_mul]; exact hy.mul hv, ?_⟩
    · rw [Units.val_mul, star_mul, mul_comm (star _), mul_mul_mul_comm, ha, hb, one_mul]
    · change a.val * b.val * (y.val * v.val) = x.val * u.val
      rw [mul_mul_mul_comm, hxy, huv]
  inv_mem' := by
    rintro a ⟨ha, x, y, hx, hy, hxy⟩
    refine ⟨?_, y, x, hy, hx, ?_⟩
    · rw [Units.val_inv_eq_inv_val, star_inv₀, ← mul_inv, ha, inv_one]
    · rw [← hxy, ← mul_assoc, Units.inv_mul, one_mul]

variable {D}

theorem globalNorm (z : fractions D) : z.val.val * star z.val.val = 1 := z.property.1

theorem presentation (z : fractions D) :
    ∃ x y : O D, IsUnit (modLevel D x) ∧ IsUnit (modLevel D y) ∧ z.val.val * y.val = x.val :=
  z.property.2

theorem norm_eq (z : fractions D) (x y : O D) (e : z.val.val * y.val = x.val) :
    x * star x = y * star y := by
  apply RingOfIntegers.ext
  change x.val * star x.val = y.val * star y.val
  rw [← e, star_mul, mul_comm (star _), mul_mul_mul_comm, globalNorm z, one_mul]

-- Reduce one admissible presentation. The equality of integral norms
-- proves that the residue ratio lies in the norm-one subgroup.
theorem present (z : fractions D) :
    ∃ u : normOne D, ∃ x y : O D, IsUnit (modLevel D y) ∧
      z.val.val * y.val = x.val ∧ u.val.val * modLevel D y = modLevel D x := by
  obtain ⟨x, y, hx, hy, e⟩ := presentation z
  let u := hx.unit * hy.unit⁻¹
  have equation : u.val * modLevel D y = modLevel D x := by
    change ((hx.unit * hy.unit⁻¹).val * hy.unit.val) = hx.unit.val
    rw [← Units.val_mul, inv_mul_cancel_right]
  have n : u.val * conjugate D u.val = 1 := by
    have hy' : IsUnit (conjugate D (modLevel D y)) := hy.map (conjugate D)
    apply (hy.mul hy').mul_right_cancel
    rw [one_mul, mul_mul_mul_comm, equation, ← map_mul (conjugate D), equation]
    change modLevel D x * modLevel D (star x) = modLevel D y * modLevel D (star y)
    rw [← map_mul, ← map_mul, norm_eq z x y e]
  exact ⟨⟨u, (normOne_iff D u).mpr n⟩, x, y, hy, e, equation⟩

end Quadratic.Level
end
