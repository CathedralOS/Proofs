import FrameHeight
import ArithmeticSource

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Frames Levels Residues Contrast Real
open scoped Classical
variable [Fintype (standardLevel D hl).Points]
    {B : ℝ} (frames : ShortBases D B)

attribute [local instance] reductionAction

def vector (p : Slot D hl) := (toForms D hl).symm (generator D hl frames p)

theorem vector_span : Submodule.span ℂ (Set.range (vector D hl frames)) = ⊤ := by
  rw [show vector D hl frames = ((toForms D hl).symm : _ → _) ∘ generator D hl frames from rfl,
    Set.range_comp, Submodule.span_image_linearEquiv, (generator D hl frames).span_eq,
    Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (toForms D hl).symm.surjective

theorem vector_mem (p : Slot D hl) : vector D hl frames p ∈ arithmetic D hl := by
  change IntegralForm D hl (toForms D hl ((toForms D hl).symm _))
  rw [LinearEquiv.apply_symm_apply]
  exact generator_mem D hl frames p

theorem vector_height (width_le : (width D : ℝ) ≤ B) (p : Slot D hl) (σ : ℂ ≃+* ℂ) :
    ‖measure (chart D hl) σ (vector D hl frames p)‖ ^ 2 ≤ (B ^ 5) ^ totalDegree D := by
  rw [arithmetic_size, vector, LinearEquiv.apply_symm_apply]
  exact height D hl frames width_le p σ

/-- A common frame size suffices. This uses the given integral subgroup
    and twist measurements with no denominator in the size bound. -/
def shortSource (width_le : (width D : ℝ) ≤ B)
    (small : let _ := Quadratic.fields cutoff;
      4 ^ D.f * (B ^ 5) ^ totalDegree D ≤ Real.exp (D.f * D.a * D.logB ^ 3)) :
    let _ := Quadratic.fields cutoff
    Short.Source (restrictedIntegers D hl) (restriction (residue D) (chart D hl).translate)
      (Measurements (chart D hl)) (D.f * D.a * D.logB ^ 3) :=
  let _ := Quadratic.fields cutoff
  let a := chart D hl
  let C := ColumnBounds.cut (residue D) a (Quadratic.Level.card D)
  { lattice := arithmetic D hl
    measure := measure a
    actions := C.actions
    stable := by
      constructor
      · intro t h v hv
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
        exact arithmetic_stable D hl u hv
      · exact (Contrast.stable a (generators (residue D) (Quadratic.Level.card D))).isometry
    range := C.range_eq
    inside := fun _ mem => mem
    generators := Set.range (vector D hl frames)
    spans := vector_span D hl frames
    small := by
      rintro _ ⟨p, rfl⟩
      refine ⟨vector_mem D hl frames p, fun σ => ?_⟩
      have length : C.actions.length = D.f :=
        (List.length_map a.translate).trans (count (residue D) (Quadratic.Level.card D))
      rw [length]
      exact (mul_le_mul_of_nonneg_left (vector_height D hl frames width_le p σ)
        (by positivity)).trans small }

end Inequality.Ramification.Localize
end
