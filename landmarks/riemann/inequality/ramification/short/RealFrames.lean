import ArchSpan
import Diameter
import FrameRadius

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Minimum Weights
open Submodule LinearMap.BilinForm
open scoped Classical InnerProductSpace
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

def improvedRadius : ℝ :=
  let _ := Quadratic.fields cutoff
  let x : ℝ := D.f * (width D : ℝ)
  4 * (FrameCost.conductor D : ℝ) * x * Real.sqrt x

include hl in
theorem coordinates :
    let _ := Quadratic.fields cutoff
    2 ≤ D.f * (width D : ℝ) := by
  let _ := Quadratic.fields cutoff
  have hf : (1 : ℝ) ≤ D.f := by exact_mod_cast (show 0 < D.f from Fintype.card_pos)
  have hw : (2 : ℝ) ≤ width D := by exact_mod_cast (show 2 ≤ width D from width_gt_one D hl)
  exact hw.trans (le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (width D)) hf)

include hl in
theorem diameter {n : ℕ}
    (dim : let _ := Quadratic.fields cutoff; n ≤ 2 * D.f * width D) :
    2 * (Real.sqrt (Covering.squares n) / (1 / (FrameCost.conductor D : ℝ))) <
      improvedRadius D := by
  let _ := Quadratic.fields cutoff
  have bound : (n : ℝ) ≤ 2 * (D.f * (width D : ℝ)) := by
    rw [← mul_assoc]
    exact_mod_cast dim
  exact Covering.diameter_bound bound (coordinates D hl) (by exact_mod_cast FrameCost.conductor_pos D)

include hl in
theorem improved_le_half : improvedRadius D ≤ FrameCost.radius D / 2 :=
  Covering.half_radius (coordinates D hl) (by exact_mod_cast FrameCost.conductor_pos D)

/- Any real realization with the correct coordinate maps, dimension
    and dual lower bound yields rational frames in every moved lattice. -/
include hl in
theorem real_frames {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [Module.Finite ℝ U]
    (dim : let _ := Quadratic.fields cutoff; Module.finrank ℝ U ≤ 2 * D.f * width D)
    (σ : E D →+* ℂ) (read : Fin (width D) → U →ₗ[ℝ] ℂ) (p : Minimum.Vector D → U)
    (coord : ∀ v i, read i (p v) = σ (v i))
    (size : ∀ v (τ : E D →+* ℂ) i, ‖τ (v i)‖ ≤ ‖p v‖)
    (L : Ambient D → Submodule ℤ U)
    (mem : ∀ X u, u ∈ L X → ∃ v, Inside D X v ∧ p v = u)
    (dual : ∀ X : Ambient D, ∀ y ∈ dualSubmodule (innerₗ U) (L X),
      y ≠ 0 → 1 / (FrameCost.conductor D : ℝ) ≤ ‖y‖) :
    Frames.ShortBases D (improvedRadius D) := by
  apply Minimum.extract
  intro X
  apply field_span σ read p coord
  have pos : 0 < (FrameCost.conductor D : ℝ) := by exact_mod_cast FrameCost.conductor_pos D
  have full := Covering.short_span (L X) (one_div_pos.mpr pos) (dual X) (diameter D hl dim)
  apply top_unique
  rw [← full]
  apply span_mono
  rintro u ⟨member, bound⟩
  obtain ⟨v, inside, rfl⟩ := mem X u member
  exact ⟨v, ⟨inside, fun τ i => (size v τ i).trans bound⟩, rfl⟩

theorem enlarge {B C : ℝ} (le : B ≤ C) (frames : Frames.ShortBases D B) :
    Frames.ShortBases D C := by
  intro X
  obtain ⟨Y, inside, small⟩ := frames X
  exact ⟨Y, inside, fun σ i j => (small σ i j).trans le⟩

end Inequality.Ramification.Pairing
end
