import ChartMass

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Levels Residues Contrast
open scoped Classical
variable [Fintype (standardLevel D hl).Points]

abbrev toForms := (standardLevel D hl).realization (sourceAction D)
abbrev reduction := ((standard D).scaling (supported D) hl).reduction hl
local instance reductionAction :
    MulAction (UnitsAt (residue D)) (standardLevel D hl).Points := (reduction D hl).action
abbrev chart : Scalars (UnitsAt (residue D)) (standardLevel D hl).Points (NormSpace D hl) :=
  (reduction D hl).coordinates (sourceAction D) (toForms D hl)

def arithmetic : AddSubgroup (NormSpace D hl) :=
  (integralForms D hl).comap (toForms D hl).toLinearMap.toAddMonoidHom

omit [Fintype (standardLevel D hl).Points] in
theorem arithmetic_stable (u : UnitsAt (residue D)) {v : NormSpace D hl}
    (h : v ∈ arithmetic D hl) : (chart D hl).translate u v ∈ arithmetic D hl := by
  let f := (toForms D hl) v
  let T := (reduction D hl).onForms (sourceAction D) u
  change IntegralForm D hl (toForms D hl ((toForms D hl).symm (T f)))
  rw [LinearEquiv.apply_symm_apply]
  exact (scalar_stable D hl u f).mpr h

theorem arithmetic_size (σ : ℂ ≃+* ℂ) (v : NormSpace D hl) :
    ‖measure (chart D hl) σ v‖ ^ 2 = ‖twisted D hl σ (toForms D hl v)‖ ^ 2 := by
  rw [twisted_sq]
  exact chart_mass (reduction D hl) (sourceAction D) σ v (change_point D hl σ (toForms D hl v))

variable {r : ℕ} (R : Representatives (standard D) hl (r : O D))

def vector (p : Slot D hl) := (toForms D hl).symm (generator D hl R p)

theorem vector_span (hr : 0 < r) :
    Submodule.span ℂ (Set.range (vector D hl R)) = ⊤ := by
  rw [show vector D hl R = ((toForms D hl).symm : _ → _) ∘ generator D hl R from rfl,
    Set.range_comp, Submodule.span_image_linearEquiv, generator_span D hl R hr]
  rw [Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (toForms D hl).symm.surjective

theorem vector_mem (p : Slot D hl) : vector D hl R p ∈ arithmetic D hl := by
  change IntegralForm D hl (toForms D hl ((toForms D hl).symm _))
  rw [LinearEquiv.apply_symm_apply]
  exact generator_mem D hl R p

end Inequality.Ramification.Symmetric
end
