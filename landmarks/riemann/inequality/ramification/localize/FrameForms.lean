import FrameClearing
import RawForms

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

/-- Pick independent rational columns separately for each point. -/
def frame {B : ℝ} (frames : ShortBases D B) (c : Point D hl) : Frame D :=
  (frames c.out).choose

theorem frame_inside {B : ℝ} (frames : ShortBases D B) (c : Point D hl) :
    Inside D c.out (frame D hl frames c) := (frames c.out).choose_spec.1

theorem frame_small {B : ℝ} (frames : ShortBases D B) (c : Point D hl) :
    Small B (frame D hl frames c) := (frames c.out).choose_spec.2

/-- This allows arbitrary raw coefficient tuples, one per point. -/
def move (Y : Frame D) : (BasisIndex D → ℂ) ≃ₗ[ℂ] (BasisIndex D → ℂ) where
  toFun v := action D Y.val *ᵥ v
  invFun v := action D (Y⁻¹).val *ᵥ v
  left_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← action_mul, Units.inv_mul, action_one, Matrix.one_mulVec]
  right_inv v := by
    dsimp only
    rw [Matrix.mulVec_mulVec, ← action_mul, Units.mul_inv, action_one, Matrix.one_mulVec]
  map_add' _ _ := Matrix.mulVec_add _ _ _
  map_smul' _ _ := Matrix.mulVec_smul _ _ _

variable {B : ℝ} (frames : ShortBases D B)
/-- Transport any independently chosen basis in each fiber to a single
    coordinate system on the space of sections. -/
def sections {I J U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (e : U ≃ₗ[ℂ] (I → V)) (F : I → (J → ℂ) ≃ₗ[ℂ] V) :
    U ≃ₗ[ℂ] (I × J → ℂ) where
  toFun v p := (F p.1).symm (e v p.1) p.2
  invFun z := e.symm fun i => F i (fun j => z (i, j))
  left_inv v := by simp
  right_inv z := by ext; simp
  map_add' v w := by ext; simp
  map_smul' z v := by ext; simp

def read : SourceForms D hl ≃ₗ[ℂ] (Slot D hl → ℂ) :=
  sections ((standardLevel D hl).evaluate (sourceAction D)) fun c =>
    (move D (frame D hl frames c)).trans (normalized D)


variable [Fintype (standardLevel D hl).Points]

def generator : Basis (Slot D hl) ℂ (SourceForms D hl) :=
  Basis.ofEquivFun (read D hl frames)

theorem generator_at (p : Slot D hl) (c : Point D hl) :
    (generator D hl frames p).val c.out =
      normalized D (action D (frame D hl frames c).val *ᵥ
        (fun s => (Pi.single p 1 : Slot D hl → ℂ) (c, s))) := by
  have eq : read D hl frames (generator D hl frames p) = Pi.single p 1 := by simp [generator]
  rw [← eq]
  exact ((congrArg (normalized D)
    ((move D (frame D hl frames c)).apply_symm_apply _)).trans
    ((normalized D).apply_symm_apply _)).symm

theorem generator_mem (p : Slot D hl) : IntegralForm D hl (generator D hl frames p) := by
  intro n X clear
  let L := standardLevel D hl
  let g := L.multiplier X
  let c := L.point X
  obtain ⟨k, eq⟩ := L.factor X
  have h : Clears (n : O D) (g.val * c.out).val := by
    have h := right_clear D clear ((standard D).chosen.inv_mem (L.small k.property))
    rw [eq, mul_inv_cancel_right] at h
    exact h
  have values : (fun s => (Pi.single p 1 : Slot D hl → ℂ) (c, s)) =
      liftInteger D ∘ (fun s => (Pi.single p 1 : Slot D hl → O D) (c, s)) := by
    funext s
    by_cases e : (c, s) = p
    · simp [e]
    · simp [Pi.single_eq_of_ne e]
  rw [L.recover (sourceAction D) _ X, generator_at]
  exact values.symm ▸ integral_value D hl (frame_inside D hl frames c) g h
    (fun s => (Pi.single p 1 : Slot D hl → O D) (c, s))

end Inequality.Ramification.Localize
end
