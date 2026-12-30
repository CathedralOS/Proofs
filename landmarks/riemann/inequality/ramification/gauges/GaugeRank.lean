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

open Frames Module
open scoped Classical

theorem gauge_smul (a : O D) {f : SourceForms D hl} (mem : GaugeIntegral D hl f) :
    GaugeIntegral D hl (liftInteger D a • f) := by
  intro X
  obtain ⟨v, eq, integral⟩ := mem X
  refine ⟨a.val • v, ?_, ?_⟩
  · change liftInteger D a • f.val X = _
    rw [eq, ← map_smul]
    exact congrArg (normalized D) (funext fun i => (map_mul (fixedLift D) a.val (v i)).symm)
  · intro w s
    let e := algebraMap (E D) (Completion D w)
    have h : e ∘ (a.val • v) = e a.val • (e ∘ v) := funext fun i => map_mul e a.val (v i)
    have ha : e a.val ∈ w.adicCompletionIntegers (E D) :=
      (diagonal_iff (E D) a.val).mpr ⟨a, rfl⟩ w
    rw [h, Matrix.mulVec_smul, Pi.smul_apply]
    exact (w.adicCompletionIntegers (E D)).mul_mem _ _ ha (integral w s)

section Coordinates
variable [Fintype (standardLevel D hl).Points] {B : ℝ} (frames : ShortBases D B)

/-- Each tuple of integral coefficients yields a gauge-integral linear
    combination of the frame vectors. -/
def combinations : (Slot D hl → O D) →+ gaugeForms D hl where
  toFun a := ⟨∑ p, liftInteger D (a p) • generator D hl frames p,
    (gaugeForms D hl).sum_mem fun p _ =>
      gauge_smul D hl (a p) (gauge_generator D hl frames p)⟩
  map_zero' := by
    apply Subtype.ext
    change ∑ p, liftInteger D ((0 : Slot D hl → O D) p) • generator D hl frames p = 0
    simp
  map_add' a b := by
    apply Subtype.ext
    change ∑ p, liftInteger D ((a + b) p) • generator D hl frames p =
      (∑ p, liftInteger D (a p) • generator D hl frames p) +
        ∑ p, liftInteger D (b p) • generator D hl frames p
    simp [add_smul, sum_add_distrib]

theorem combinations_injective : Function.Injective (combinations D hl frames) := by
  intro a b eq
  let F := generator D hl frames
  have e : ∑ p, liftInteger D (a p) • F p = ∑ p, liftInteger D (b p) • F p :=
    congrArg Subtype.val eq
  funext p
  have same := congrArg (fun z => F.repr z p) e
  have val : liftInteger D (a p) = liftInteger D (b p) := by simpa [Finsupp.single_apply] using same
  exact RingOfIntegers.ext ((fixedLift D).injective val)

end Coordinates

/-- Full rank needs no numerical frame estimate. -/
theorem gauge_rank :
    Module.finrank ℤ (gaugeForms D hl) =
      Module.finrank ℂ (SourceForms D hl) * Module.finrank ℚ (E D) := by
  let _ : Finite (standardLevel D hl).Points := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  obtain ⟨_, frames⟩ := Grid.short_bases D hl
  have dim : Module.finrank ℂ (SourceForms D hl) = Fintype.card (Slot D hl) :=
    Module.finrank_eq_card_basis (generator D hl frames)
  have size : Module.finrank ℤ (Slot D hl → O D) =
      Module.finrank ℂ (SourceForms D hl) * Module.finrank ℚ (E D) := by
    rw [dim, Module.finrank_pi_fintype]
    simp [RingOfIntegers.rank]
  have le : gaugeForms D hl ≤ integralForms D hl := fun _ => gauge_integral D hl
  have fin := (integral_free D hl).1
  have small := (gauge_free D hl).1
  apply le_antisymm
  · rw [← integral_rank D hl]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (AddSubgroup.inclusion le).toIntLinearMap) (AddSubgroup.inclusion_injective le)
  · rw [← size]
    exact LinearMap.finrank_le_finrank_of_injective
      (f := (combinations D hl frames).toIntLinearMap) (combinations_injective D hl frames)

end Inequality.Ramification.Localize
end
