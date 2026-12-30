import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
noncomputable section
open NumberField Complex Polynomial InfinitePlace Module IntermediateField
namespace Quadratic
variable (d : ℕ)

-- @base

instance : Unique (InfinitePlace (QuadField d)) where
  default := mk (val (QuadField d)).toRingHom
  -- `K` is totally complex of degree `2`, so it has one infinite place
  uniq w := Fintype.card_le_one_iff.mp
    (by
      have count : finrank ℚ (QuadField d) = 2 * Fintype.card (InfinitePlace (QuadField d)) := by
        simp [← sum_mult_eq, mul_comm]
      rw [finrank_eq_two] at count
      omega) w _

open Subalgebra Int Algebra Ideal ZMod
lemma four_dvd_d_add_one : 4 ∣ d + 1 := by grind [Fact]

instance : IsQuadraticExtension ℚ (QuadField d) := ⟨finrank_eq_two d⟩

instance : IsCMField (QuadField d) := .ofCMExtension ℚ _
instance : StarRing (𝓞 (QuadField d)) where
  star := IsCMField.ringOfIntegersComplexConj _
  star_add _ _ := map_add _ _ _
  star_mul _ _ := (map_mul _ _ _).trans (mul_comm ..)
  star_involutive x := RingOfIntegers.ext (IsCMField.complexConj_apply_apply _ x.val)

@[simp] lemma coe_star_int (x : 𝓞 (QuadField d)) :
    ((star x : 𝓞 (QuadField d)) : QuadField d) = star x.val := rfl

@[simp]
lemma coe_star_eq_conj (y : QuadField d) : ((star y : QuadField d) : ℂ) = starRingEnd ℂ (y : ℂ) :=
  IsCMField.complexEmbedding_complexConj _ (QuadField d).val.toRingHom y

-- @norm

end QuadField
end Quadratic
end
