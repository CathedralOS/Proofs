import Field
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois

noncomputable section
open NumberField Complex Polynomial InfinitePlace Module IntermediateField AddChar
namespace Quadratic
namespace QuadField

-- @gauss
end QuadField

open IsCyclotomicExtension IsCMField
variable (d q : ℕ) [Fact (d % 4 = 3)] [Fact d.Prime] [NeZero q]

abbrev Tower := CyclotomicField q (QuadField d)
local instance nonzeroOrder : NeZero (↑(q * d) : ℚ) :=
  ⟨Nat.cast_ne_zero.mpr (mul_ne_zero (NeZero.ne q) (Fact.out : d.Prime).ne_zero)⟩

local instance largeCyclo : IsCyclotomicExtension {q * d} ℚ (CyclotomicField (q * d) ℚ) :=
  CyclotomicField.isCyclotomicExtension _ _

/-- The Gauss sum gives the embedding of K. The primitive q-th root
then extends this to K(ζ) by the splitting field property. -/
def embedding : Tower d q →ₐ[ℚ] CyclotomicField (q * d) ℚ :=
  have root := zeta_spec (q * d) ℚ (CyclotomicField (q * d) ℚ)
  let := (QuadField.embOfPrimitiveRoot d (root.pow NeZero.one_le rfl)).toAlgebra
  (SplittingField.lift _ (by
    rw [map_cyclotomic, cyclotomic_eq_prod_X_sub_primitiveRoots (root.pow NeZero.one_le (mul_comm q d))]; simp)).toRatAlgHom

instance : IsAbelianGalois ℚ (Tower d q) :=
  (isAbelianGalois {q * d} ..).of_algHom (embedding d q)

instance : IsTotallyComplex (Tower d q) := isTotallyComplex_of_algebra (QuadField d) _

instance : StarRing (𝓞 (Tower d q)) where
  star := ringOfIntegersComplexConj _
  star_add _ _ := map_add _ _ _
  star_mul _ _ := (map_mul _ _ _).trans (mul_comm ..)
  star_involutive x := RingOfIntegers.ext (complexConj_apply_apply _ x.val)

/-- Only divisibility by four is needed to construct the imaginary unit. -/
lemma imaginary (four : 4 ∣ q) : ∃ i : 𝓞 (Tower d q), i * i = -1 ∧ star i = -i := by
  have root := zeta_spec q (QuadField d) (Tower d q)
  obtain ⟨n, hn⟩ : ∃ n, q = n * 4 := exists_eq_mul_left_of_dvd four
  let i := root.toInteger ^ n
  have order : IsPrimitiveRoot i 4 := root.toInteger_isPrimitiveRoot.pow (NeZero.pos q) hn
  have square : i ^ 2 = -1 := (order.pow (by decide) rfl).eq_neg_one_of_two_right
  let unit := (order.isUnit (by decide)).unit
  have finite : IsOfFinOrder unit := (order.isUnit_unit (by decide)).isOfFinOrder (by decide)
  have inv : star i * i = 1 := by
    change (unitsComplexConj _ unit * unit : (𝓞 (Tower d q))ˣ).val = 1
    rw [show unitsComplexConj _ unit = unit⁻¹ from unitsComplexConj_torsion _ ⟨unit, finite⟩,
        inv_mul_cancel, Units.val_one]
  exact ⟨i, by grind, by grind⟩

end Quadratic
end
