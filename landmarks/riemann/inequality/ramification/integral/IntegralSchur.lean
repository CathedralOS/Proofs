import SchurDegree

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- The same polynomial evaluated over the integers of the CM field. -/
def integerSchur (A : Mat D (O D)) : Matrix (BasisIndex D) (BasisIndex D) (O D) :=
  Matrix.of fun s t => ∏ τ,
    orbitEntry (A.map (RingOfIntegers.mapRingHom (conjugateAt D τ))) (s τ) (t τ)

theorem integer_embedding (A : Mat D (O D)) :
    (integerSchur D A).map (algebraMap (O D) (E D)) =
      arithmeticSchur D (A.map (algebraMap (O D) (E D))) := by
  ext s t
  rw [Matrix.map_apply, integerSchur, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun τ _ =>
    map_orbit (algebraMap (O D) (E D)) (A.map (RingOfIntegers.mapRingHom (conjugateAt D τ)))
      (s τ) (t τ)

variable (g : (standard D).rational) {r : O D}

theorem integral_entry (clear : Clears r g.val.val) (i j : Fin (width D)) :
    ∃ x : O D, r.val * (standard D).matrices g i j = x.val := by
  apply (diagonal_iff (E D) _).mp
  have h : Clears r ((standard D).ambient g.val) := clear
  rw [(standard D).rational_map] at h
  rw [map_mul]
  exact h i j

def clearMatrix (clear : Clears r g.val.val) : Mat D (O D) :=
  Matrix.of fun i j => (integral_entry D g clear i j).choose

theorem clearMatrix_val (clear : Clears r g.val.val) :
    (clearMatrix D g clear).map (algebraMap (O D) (E D)) = r.val • (standard D).matrices g := by
  ext i j
  exact (integral_entry D g clear i j).choose_spec.symm

def clearedSchur (clear : Clears r g.val.val) :=
  integerSchur D (clearMatrix D g clear)

theorem cleared_val (clear : Clears r g.val.val) :
    (clearedSchur D g clear).map (algebraMap (O D) (E D)) =
      centralWeight D r.val • arithmeticSchur D ((standard D).matrices g) := by
  rw [clearedSchur, integer_embedding, clearMatrix_val, arithmetic_scale]

include hl

theorem cleared_embedding (clear : Clears r g.val.val) (s t : BasisIndex D) :
    fixedLift D (clearedSchur D g clear s t).val =
      fixedLift D (centralWeight D r.val) * sourceSchur D g s t := by
  have eq : (clearedSchur D g clear s t).val =
      centralWeight D r.val * arithmeticSchur D ((standard D).matrices g) s t :=
    congrArg (fun M => M s t) (cleared_val D g clear)
  rw [eq, map_mul]
  exact congrArg (_ * ·) (congrArg (fun M => M s t) (arithmetic_embedding D hl g))

theorem clear_natural {n : ℕ} (clear : Clears (n : O D) g.val.val) (s t : BasisIndex D) :
    fixedLift D (clearedSchur D g clear s t).val =
      (n : ℂ) ^ totalDegree D * sourceSchur D g s t := by
  rw [cleared_embedding D hl]
  change fixedLift D (centralWeight D (n : E D)) * _ = _
  rw [central_nat, map_pow, map_natCast]

end Inequality.Ramification.Symmetric
end
