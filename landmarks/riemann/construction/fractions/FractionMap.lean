import Fractions
import Cross

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} {D : @Data P (fields cutoff)}

private def value (z : fractions D) : normOne D := (present z).choose

-- The formula holds for every presentation, even when the second
-- denominator b is not itself invertible modulo N.
private theorem equation (z : fractions D) (a b : O D) (h : z.val.val * b.val = a.val) :
    (value z).val.val * modLevel D b = modLevel D a := by
  obtain ⟨x, y, hy, e, eq⟩ := (present z).choose_spec
  have cross : x * b = a * y := by
    apply RingOfIntegers.ext
    change x.val * b.val = a.val * y.val
    rw [← h, ← e, mul_right_comm]
  refine Transported.cross_fraction (ModN D) (· * ·) Eq IsUnit
    (fun _ _ _ => Eq.trans) mul_right_comm (fun _ _ k => congrArg (· * k))
    (fun _ _ _ hk => hk.mul_right_cancel) _ _ _ _ _ hy eq ?_
  rw [← map_mul, ← map_mul, cross]

variable (D)

def reduce : fractions D →* normOne D where
  toFun := value
  map_one' := by
    apply Subtype.ext
    apply Units.ext
    simpa using equation (1 : fractions D) 1 1 (by simp)
  map_mul' z w := by
    obtain ⟨x, y, -, hy, e⟩ := presentation z
    obtain ⟨a, b, -, hb, h⟩ := presentation w
    have pair : (z * w).val.val * (y * b).val = (x * a).val := by
      change z.val.val * w.val.val * (y.val * b.val) = x.val * a.val
      rw [mul_mul_mul_comm, e, h]
    apply Subtype.ext
    apply Units.ext
    apply (hy.mul hb).mul_right_cancel
    change (value (z * w)).val.val * _ = (value z).val.val * (value w).val.val * _
    rw [mul_mul_mul_comm (value z).val.val, equation z x y e, equation w a b h, ← map_mul,
      ← map_mul, equation _ _ _ pair]

theorem reduce_eq (z : fractions D) (a b : O D) (h : z.val.val * b.val = a.val) :
    (reduce D z).val.val * modLevel D b = modLevel D a :=
  equation z a b h

theorem reduce_kernel (z : fractions D) (a b : O D) (h : z.val.val * b.val = a.val)
    (hb : IsUnit (modLevel D b)) : reduce D z = 1 ↔ a - b ∈ modulus D := by
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change reduce D z = 1 ↔ modLevel D a = modLevel D b
  rw [← reduce_eq D z a b h]
  constructor
  · intro e
    rw [e]
    exact one_mul _
  · intro e
    exact Subtype.ext (Units.ext (hb.mul_right_cancel (e.trans (one_mul _).symm)))

def toResidues : fractions D →* UnitsAt (residue D) :=
  (residueUnits D).toMonoidHom.comp (reduce D)

end Quadratic.Level
end
