import FormVectors
import GeneratorBudget

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Levels Residues Contrast Real
open scoped Classical
variable [Fintype (standardLevel D hl).Points]

attribute [local instance] reductionAction

def restrictedIntegers : Set (Vec (Rank (residue D) (chart D hl))) :=
  {v | restriction (residue D) (chart D hl).translate v ∈ arithmetic D hl}

def shortSource {r : ℕ} (hr : 0 < r) (R : Representatives (standard D) hl (r : O D))
    (small : allowance D r) :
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
    generators := Set.range (vector D hl R)
    spans := vector_span D hl R hr
    small := by
      rintro _ ⟨p, rfl⟩
      refine ⟨vector_mem D hl R p, fun σ => ?_⟩
      have length : C.actions.length = D.f :=
        (List.length_map a.translate).trans (count (residue D) (Quadratic.Level.card D))
      rw [length, arithmetic_size D hl, vector, LinearEquiv.apply_symm_apply]
      exact (mul_le_mul_of_nonneg_left (height_le D hl R p σ) (by positivity)).trans small }

end Inequality.Ramification.Symmetric
end
