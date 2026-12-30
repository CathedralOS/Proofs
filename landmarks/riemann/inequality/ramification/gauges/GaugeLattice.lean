import GaugeDenominator
import GaugeGenerators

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

/-- Rational unnormalized values satisfying all finite-place tests. -/
def gaugeForms : AddSubgroup (SourceForms D hl) where
  carrier := {f | GaugeIntegral D hl f}
  zero_mem' := by
    intro X
    refine ⟨0, ?_, ?_⟩
    · change (0 : Vec _) = _
      simp
    · intro w s
      simp [Matrix.mulVec, dotProduct]
  add_mem' {f g} hf hg := by
    intro X
    obtain ⟨v, fv, hv⟩ := hf X
    obtain ⟨u, gu, hu⟩ := hg X
    refine ⟨v + u, ?_, ?_⟩
    · change f.val X + g.val X = _
      rw [fv, gu, ← map_add]
      exact congrArg (normalized D) (funext fun i => (map_add (fixedLift D) (v i) (u i)).symm)
    · intro w s
      let e := algebraMap (E D) (Completion D w)
      have eq : e ∘ (v + u) = e ∘ v + e ∘ u := funext fun i => map_add e (v i) (u i)
      rw [eq, Matrix.mulVec_add, Pi.add_apply]
      exact (w.adicCompletionIntegers (E D)).add_mem _ _ (hv w s) (hu w s)
  neg_mem' {f} hf := by
    intro X
    obtain ⟨v, fv, hv⟩ := hf X
    refine ⟨-v, ?_, ?_⟩
    · change -f.val X = _
      rw [fv, ← map_neg]
      exact congrArg (normalized D) (funext fun i => (map_neg (fixedLift D) (v i)).symm)
    · intro w s
      let e := algebraMap (E D) (Completion D w)
      have eq : e ∘ (-v) = -(e ∘ v) := funext fun i => map_neg e (v i)
      rw [eq, Matrix.mulVec_neg, Pi.neg_apply]
      exact (w.adicCompletionIntegers (E D)).neg_mem _ (hv w s)

/-- The gauge test is preserved by every integral right translation
    for which the translated section has the required level. -/
theorem gauge_translate {f h : SourceForms D hl} {Y : Ambient D}
    (hy : Y ∈ (standard D).chosen) (move : ∀ X, h.val X = f.val (X * Y))
    (mem : GaugeIntegral D hl f) : GaugeIntegral D hl h := by
  intro X
  obtain ⟨v, value, integral⟩ := mem (X * Y)
  refine ⟨v, (move X).trans value, ?_⟩
  intro w s
  have h := local_apply D w (chosen_integral D hy) (integral w) s
  have eq : Y.val * ((X * Y)⁻¹).val = (X⁻¹).val :=
    congrArg Subtype.val (show Y * (X * Y)⁻¹ = X⁻¹ by simp [_root_.mul_inv_rev])
  rwa [Matrix.mulVec_mulVec, ← local_mul, eq] at h

theorem gauge_free :
    Module.Finite ℤ (gaugeForms D hl) ∧ Module.Free ℤ (gaugeForms D hl) := by
  have finite := (integral_free D hl).1
  have free := (integral_free D hl).2
  have le : gaugeForms D hl ≤ integralForms D hl := fun _ => gauge_integral D hl
  let m := (AddSubgroup.inclusion le).toIntLinearMap
  have inject : Function.Injective m := AddSubgroup.inclusion_injective le
  have fin := Module.Finite.of_injective m inject
  have torsion : Module.IsTorsionFree ℤ (gaugeForms D hl) :=
    inject.moduleIsTorsionFree m (map_smul m)
  exact ⟨fin, inferInstance⟩

end Inequality.Ramification.Localize
end
