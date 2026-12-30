import IntegralResidue
import ClearAdeles

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Frames

def forward (X : Ambient D) (Y : Frame D) :=
  (X⁻¹).val * Y.val.map (embed D)

def backward (X : Ambient D) (Y : Frame D) :=
  (Y⁻¹).val.map (embed D) * X.val

theorem backward_forward (X : Ambient D) (Y : Frame D) :
    backward D X Y * forward D X Y = 1 := by
  have inv : X.val * (X⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel X)
  rw [backward, forward, Matrix.mul_assoc, ← Matrix.mul_assoc X.val, inv, Matrix.one_mul,
    ← Matrix.map_mul, Units.inv_mul]
  apply Matrix.ext
  intro i j
  change embed D ((1 : Mat D (E D)) i j) = (1 : Mat D (A D)) i j
  simp [Matrix.one_apply]

def ClearsInverse (X : Ambient D) (Y : Frame D) (r : ℕ) :=
  Integral ((r : A D) • backward D X Y)

theorem clear_inverse (X : Ambient D) (Y : Frame D) : ∃ r : ℕ, 0 < r ∧ ClearsInverse D X Y r := by
  obtain ⟨r, hr, h⟩ := clear_family (E D)
    (fun p : Fin (width D) × Fin (width D) => backward D X Y p.1 p.2)
  refine ⟨r, hr, fun i j => ?_⟩
  have e := h (i, j)
  rw [map_natCast] at e
  exact e

def basisAction (Y : Frame D) (u : Raw D) : Raw D := arithmeticSchur D Y.val *ᵥ u

theorem undo (Y : Frame D) (v : Raw D) :
    basisAction D Y (basisAction D Y⁻¹ v) = v := by
  rw [basisAction, basisAction, Matrix.mulVec_mulVec, ← frame_mul, Units.mul_inv, frame_one,
    Matrix.one_mulVec]

/-- In the coordinates given by the columns of S(Y), the local gauge
    applies the coefficient matrix of X⁻¹Y. -/
theorem frame_at (X : Ambient D) (Y : Frame D) (u : Raw D) (w : Place D) :
    IntegralAt D X (basisAction D Y u) w ↔
      ∀ i, (localMatrix D w (forward D X Y) *ᵥ
        (algebraMap (E D) (Completion D w) ∘ u)) i ∈ w.adicCompletionIntegers (E D) := by
  let e := algebraMap (E D) (Completion D w)
  have eq : e ∘ basisAction D Y u = (arithmeticSchur D Y.val).map e *ᵥ (e ∘ u) :=
    funext (RingHom.map_mulVec _ _ _)
  unfold IntegralAt
  rw [eq, Matrix.mulVec_mulVec, forward, local_mul, local_field]

def fiber (X : Ambient D) (Y : Frame D) : Set (Raw D) :=
  {u | ∀ w, IntegralAt D X (basisAction D Y u) w}

def denominator (r : ℕ) : O D := (r : O D) ^ totalDegree D

theorem denominator_ne {r : ℕ} (pos : 0 < r) : denominator D r ≠ 0 :=
  pow_ne_zero _ (Nat.cast_ne_zero.mpr pos.ne')

variable {X : Ambient D} {Y : Frame D} {r : ℕ}

theorem lower_inclusion (inside : Inside D X Y) :
    Set.range (liftValues D) ⊆ fiber D X Y := by
  rintro _ ⟨a, rfl⟩ w
  apply (frame_at D X Y _ w).mpr
  exact local_apply D w inside (fun i => (diagonal_iff _ _).mpr ⟨a i, rfl⟩ w)

theorem upper_inclusion (clear : ClearsInverse D X Y r) :
    fiber D X Y ⊆ {u | (denominator D r).val • u ∈ Set.range (liftValues D)} := by
  intro u mem
  have entries (i : BasisIndex D) :
      ∃ z : O D, (denominator D r).val * u i = z.val := by
    apply (diagonal_iff (E D) _).mp
    intro w
    have ok := (frame_at D X Y u w).mp (mem w)
    have h := local_apply D w clear ok i
    rw [Matrix.mulVec_mulVec, ← local_mul, Matrix.smul_mul, backward_forward,
      central, Matrix.smul_mulVec, Matrix.one_mulVec] at h
    have cast : (denominator D r).val = (r : E D) ^ totalDegree D := by
      change algebraMap (O D) (E D) ((r : O D) ^ totalDegree D) = _
      rw [map_pow, map_natCast]
    change algebraMap (E D) (Completion D w) ((denominator D r).val * u i) ∈ _
    rw [cast, map_mul, map_pow, map_natCast]
    exact h
  choose a ha using entries
  exact ⟨a, funext fun i => (ha i).symm⟩

end Inequality.Ramification.Localize
end
