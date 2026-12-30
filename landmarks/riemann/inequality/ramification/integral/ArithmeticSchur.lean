import OrbitEntries

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Conjugate the cyclotomic automorphism before applying the fixed CM lift. -/
def conjugateAt (τ : Label D) : E D →+* E D :=
  (starRingEnd _).comp (automorphism D τ).toAlgHom.toRingHom

theorem conjugateAt_apply (τ : Label D) (x : E D) :
    fixedLift D (conjugateAt D τ x) = Star.star (complexAt D τ x) :=
  IsCMField.complexEmbedding_complexConj _ (fixedLift D).toRingHom (automorphism D τ x)

/-- Polynomial formula over the original number field, including singular matrices. -/
def arithmeticSchur (A : Mat D (E D)) : Matrix (BasisIndex D) (BasisIndex D) (E D) :=
  Matrix.of fun s t =>
    ∏ τ, orbitEntry (A.map (conjugateAt D τ)) (s τ) (t τ)

variable (g : (standard D).rational)
include hl

theorem local_entry (τ : Label D) (s t : SymbolsAt D τ) :
    fixedLift D (orbitEntry (((standard D).matrices g).map (conjugateAt D τ)) s t) =
      localSchur D g τ s t := by
  let σ := (starRingEnd ℂ).comp (complexAt D τ)
  let u := Coefficients.atEmbedding D σ g
  have match_entry : (((standard D).matrices g).map (conjugateAt D τ)).map
      (fixedLift D).toRingHom = u.val := by
    ext i j
    exact conjugateAt_apply D τ ((standard D).matrices g i j)
  have eq := local_stable D hl g τ
  rw [localMinors, localFilling, filling_eq, minors_eq] at eq
  exact (map_orbit (fixedLift D).toRingHom _ s t).trans
    ((congrArg (fun M => orbitEntry M s t) match_entry).trans
      (orbit_eq_of_filling u (localSchur D g τ) eq s t))

theorem arithmetic_embedding :
    (arithmeticSchur D ((standard D).matrices g)).map (fixedLift D) = sourceSchur D g := by
  ext s t
  rw [Matrix.map_apply, arithmeticSchur, Matrix.of_apply, map_prod]
  exact Finset.prod_congr rfl fun τ _ => local_entry D hl g τ (s τ) (t τ)

theorem arithmetic_mul (h : (standard D).rational) :
    arithmeticSchur D ((standard D).matrices (g * h)) =
      arithmeticSchur D ((standard D).matrices g) * arithmeticSchur D ((standard D).matrices h) := by
  ext s t
  apply (fixedLift D).injective
  have entry (x : (standard D).rational) (a b : BasisIndex D) :
      fixedLift D (arithmeticSchur D ((standard D).matrices x) a b) = sourceSchur D x a b :=
    congrArg (fun M => M a b) (arithmetic_embedding D hl x)
  change fixedLift D _ = fixedLift D _
  rw [entry, schur_mul D hl, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  symm
  exact Finset.sum_congr rfl fun u _ => (map_mul (fixedLift D) _ _).trans
    (congrArg₂ (· * ·) (entry g s u) (entry h u t))

end Inequality.Ramification.Symmetric
end
