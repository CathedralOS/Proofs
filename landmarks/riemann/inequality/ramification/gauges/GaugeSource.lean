import FrameSource
import GaugeLattice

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

open Frames Levels Residues Contrast
open scoped Classical
attribute [local instance] reductionAction

def gauge : AddSubgroup (NormSpace D hl) :=
  (gaugeForms D hl).comap (toForms D hl).toLinearMap.toAddMonoidHom

theorem gauge_stable (u : UnitsAt (residue D)) {v : NormSpace D hl}
    (mem : v ∈ gauge D hl) : (chart D hl).translate u v ∈ gauge D hl := by
  let f := (toForms D hl) v
  let R := reduction D hl
  change GaugeIntegral D hl (toForms D hl ((toForms D hl).symm (R.onForms (sourceAction D) u f)))
  rw [LinearEquiv.apply_symm_apply]
  exact gauge_translate D hl (R.inside (R.lift u)) (fun _ => rfl) mem

variable [Fintype (standardLevel D hl).Points] {B : ℝ} (frames : ShortBases D B)

theorem vector_gauge (p : Slot D hl) : vector D hl frames p ∈ gauge D hl := by
  change GaugeIntegral D hl (toForms D hl ((toForms D hl).symm _))
  rw [LinearEquiv.apply_symm_apply]
  exact gauge_generator D hl frames p

/-- Impose every finite-place condition before taking residue differences. -/
def gaugeSource (width_le : (width D : ℝ) ≤ B)
    (small : let _ := Quadratic.fields cutoff;
      4 ^ D.f * (B ^ 5) ^ totalDegree D ≤ Real.exp (D.f * D.a * D.logB ^ 3)) :
    let _ := Quadratic.fields cutoff
    Short.Source (restrictedIntegers D hl) (restriction (residue D) (chart D hl).translate)
      (Measurements (chart D hl)) (D.f * D.a * D.logB ^ 3) :=
  let _ := Quadratic.fields cutoff
  let a := chart D hl
  let C := ColumnBounds.cut (residue D) a (Quadratic.Level.card D)
  { lattice := gauge D hl
    measure := measure a
    actions := C.actions
    stable := by
      constructor
      · intro t h v hv
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp h
        exact gauge_stable D hl u hv
      · exact (Contrast.stable a (generators (residue D) (Quadratic.Level.card D))).isometry
    range := C.range_eq
    inside := fun _ mem => gauge_integral D hl mem
    generators := Set.range (vector D hl frames)
    spans := vector_span D hl frames
    small := by
      rintro _ ⟨p, rfl⟩
      refine ⟨vector_gauge D hl frames p, fun σ => ?_⟩
      have length : C.actions.length = D.f :=
        (List.length_map a.translate).trans (count (residue D) (Quadratic.Level.card D))
      rw [length]
      exact (mul_le_mul_of_nonneg_left (vector_height D hl frames width_le p σ)
        (by positivity)).trans small }

end Inequality.Ramification.Localize
end
