import DifferenceIndex
import IntegralRank
import FormBasis

noncomputable section
namespace Inequality.Ramification.Balanced
open Module New NumberField Residues Quadratic.Level Quadratic.Level.Finite
open Definite _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

abbrev translation :=
  (((standard D).scaling (supported D) hl).reduction hl).onForms (sourceAction D)

abbrev restricted := space (D := D) (residue D) (translation D hl)

abbrev balancedForms := part (integralForms D hl) (restricted D hl)

abbrev differencesImage :=
  generated (D := D) (residue D) (Quadratic.Level.card D) (translation D hl) (integralForms D hl)

theorem stable (u : UnitsAt (residue D)) (f : SourceForms D hl)
    (hf : f ∈ integralForms D hl) : translation D hl u f ∈ integralForms D hl :=
  (scalar_stable D hl u f).mpr hf

theorem source_span :
    Submodule.span ℂ (balancedForms D hl : Set (SourceForms D hl)) = restricted D hl :=
  residue_span (D := D) (residue D) (Quadratic.Level.card D) (translation D hl)
    (integralForms D hl) (stable D hl) (form_span D hl)

theorem source_free :
    Module.Finite ℤ (balancedForms D hl) ∧ Module.Free ℤ (balancedForms D hl) := by
  obtain ⟨fin, free⟩ := integral_free D hl
  exact ⟨part_finite _ _, part_free _ _⟩

theorem source_closed : ClosedUnder (liftInteger D) (balancedForms D hl) :=
  part_closed _ _ _ fun a _ h => integral_smul D hl a h

theorem source_rank :
    finrank ℤ (balancedForms D hl) =
      finrank ℂ (restricted D hl) * finrank ℚ (E D) := by
  have := (integral_free D hl).1
  have := Grid.finite D hl
  let _ := Fintype.ofFinite (standardLevel D hl).Points
  have := ((standardLevel D hl).evaluate (sourceAction D)).symm.finiteDimensional
  have inj : Function.Injective (liftInteger D) := fun _ _ h =>
    RingOfIntegers.ext ((Weights.fixedLift D).injective h)
  rw [← RingOfIntegers.rank]
  apply part_rank (liftInteger D) (integralForms D hl) (restricted D hl) inj
    (fun a _ h => integral_smul D hl a h) (form_span D hl) _ (source_span D hl)
  rw [RingOfIntegers.rank, integral_rank]

theorem source_fraction :
    letI := Quadratic.fields cutoff
    (D.N - 1) ^ D.f * finrank ℤ (balancedForms D hl) =
      (D.N - 2) ^ D.f * finrank ℤ (integralForms D hl) := by
  let _ := Quadratic.fields cutoff
  let L := standardLevel D hl
  let ρ := sourceAction D
  let R := ((standard D).scaling (supported D) hl).reduction hl
  let _ := R.action
  have := Grid.finite D hl
  let _ := Fintype.ofFinite L.Points
  have := (L.evaluate ρ).symm.finiteDimensional
  let a := R.coordinates ρ (LinearEquiv.refl ℂ (SourceForms D hl))
  rw [source_rank, integral_rank, ← Nat.mul_assoc, ← Nat.mul_assoc]
  exact congrArg (· * finrank ℚ (E D))
    (Contrast.fraction (D := D) (residue D) a (Quadratic.Level.card D))

theorem source_index :
    letI := Quadratic.fields cutoff
    differencesImage D hl ≤ balancedForms D hl ∧
      (differencesImage D hl).relIndex (balancedForms D hl) ∣
        ((D.N - 1) ^ D.f) ^ finrank ℤ (balancedForms D hl) := by
  obtain ⟨fin, free⟩ := integral_free D hl
  exact ⟨generated_le (D := D) (residue D) (Quadratic.Level.card D) _ _ (stable D hl),
    difference_index (D := D) (residue D) (Quadratic.Level.card D) _ _ (stable D hl)⟩

end Inequality.Ramification.Balanced
end
