import FrameAction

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

open Frames

abbrev Frame := BasisMatrix (E D) (Fin (width D))
abbrev Point := (standardLevel D hl).Points
abbrev Values := BasisIndex D → O D

/-- One rational frame in the moved lattice, without a global denominator. -/
def Inside (X : Ambient D) (Y : Frame D) :=
  Integral ((X⁻¹).val * Y.val.map (embed D))

theorem right_integral {n : ℕ} {X Z : Mat D (A D)} (h : Clears (n : O D) X)
    (hz : Integral Z) : Clears (n : O D) (X * Z) := by
  intro i j
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply (integers (E D)).sum_mem
  intro k _
  rw [← mul_assoc]
  exact (integers (E D)).mul_mem (h i k) (hz k j)

/-- For a point γX, multiplying the cleared adelic matrix by X⁻¹Y
    gives nγY, which is rational and integral at every finite place. -/
theorem clear_frame {X : Ambient D} {Y : Frame D} (inside : Inside D X Y)
    (g : (standard D).rational) {n : ℕ} (clear : Clears (n : O D) (g.val * X).val) :
    ∃ C : Mat D (O D), C.map (algebraMap (O D) (E D)) =
      (n : E D) • ((standard D).matrices g * Y.val) := by
  have h := right_integral D clear inside
  have eq : (g.val * X).val * ((X⁻¹).val * Y.val.map (embed D)) =
      ((standard D).matrices g * Y.val).map (embed D) := by
    change g.val.val * X.val * _ = _
    have inv : X.val * (X⁻¹).val = 1 := congrArg Subtype.val (mul_inv_cancel X)
    have rational : g.val.val = ((standard D).matrices g).map (embed D) :=
      (standard D).rational_map g
    rw [Matrix.map_mul, ← Matrix.mul_assoc, Matrix.mul_assoc g.val.val, inv, Matrix.mul_one, rational]
  rw [eq] at h
  have atEntry (i j : Fin (width D)) :
      ∃ c : O D, (n : E D) * ((standard D).matrices g * Y.val) i j = c.val := by
    apply (diagonal_iff (E D) _).mp
    rw [map_mul]
    exact h i j
  exact ⟨Matrix.of fun i j => (atEntry i j).choose,
    Matrix.ext fun i j => (atEntry i j).choose_spec.symm⟩

include hl

theorem coefficient_matrix {X : Ambient D} {Y : Frame D} (inside : Inside D X Y)
    (g : (standard D).rational) {n : ℕ} (clear : Clears (n : O D) (g.val * X).val) :
    ∃ M : Matrix (BasisIndex D) (BasisIndex D) (O D), M.map (liftInteger D) =
      (n : ℂ) ^ totalDegree D • (sourceSchur D g * action D Y.val) := by
  obtain ⟨C, eq⟩ := clear_frame D inside g clear
  refine ⟨integerSchur D C, ?_⟩
  have reduce : (integerSchur D C).map (liftInteger D) =
      action D (C.map (algebraMap (O D) (E D))) :=
    congrArg (fun Z => Z.map (fixedLift D).toRingHom) (integer_embedding D C)
  rw [reduce, eq, ← arithmetic_embedding D hl g]
  change _ = _ • (action D ((standard D).matrices g) * _)
  rw [← action_mul]
  ext i j
  simp only [action, arithmetic_scale, central_nat, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, map_mul, map_pow, map_natCast]

theorem integral_value {X : Ambient D} {Y : Frame D} (inside : Inside D X Y)
    (g : (standard D).rational) {n : ℕ} (clear : Clears (n : O D) (g.val * X).val)
    (v : Values D) :
    (n : ℂ) ^ totalDegree D • sourceAction D g
      (normalized D (action D Y.val *ᵥ (liftInteger D ∘ v))) ∈ Set.range (integralVector D) := by
  obtain ⟨M, eq⟩ := coefficient_matrix D hl inside g clear
  refine ⟨M *ᵥ v, ?_⟩
  change normalized D (liftInteger D ∘ (M *ᵥ v)) = _
  have vec : liftInteger D ∘ (M *ᵥ v) =
      M.map (liftInteger D) *ᵥ (liftInteger D ∘ v) := funext (RingHom.map_mulVec _ _ _)
  rw [vec, eq, Matrix.smul_mulVec, map_smul, ← Matrix.mulVec_mulVec, normalized_action]

end Inequality.Ramification.Localize
end
