import IntegralRank

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

section Orbit

variable {R : Type} [CommSemiring R] {k a : ℕ}

def words (A : Matrix (Fin k) (Fin k) R) : Matrix (Word k a) (Word k a) R :=
  Matrix.of fun x y => ∏ i, A (x i) (y i)

def fill : Matrix (Word k a) (Sym (Fin k) a) R :=
  Matrix.of fun x s => if label x = s then 1 else 0

theorem words_mul (A B : Matrix (Fin k) (Fin k) R) :
    words (a := a) (A * B) = words A * words B := by
  ext x y
  simp only [words, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

/-- The column sum does not depend on the choice of row representative. -/
theorem entry (A : Matrix (Fin k) (Fin k) R) (x : Word k a) (t : Sym (Fin k) a) :
    (words (a := a) A * fill (k := k) (a := a) (R := R)) x t = orbitEntry A (label x) t := by
  obtain ⟨e, eq⟩ := orbit (onto (label x)).choose_spec.symm
  rw [Matrix.mul_apply, orbitEntry, ← eq]
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl (Fin k)))
  intro y
  change (∏ i, A (x i) (y i)) * (if label y = t then 1 else 0) =
    if label (y ∘ e) = t then ∏ i, A (x (e i)) (y (e i)) else 0
  rw [Equiv.prod_comp e (fun i => A (x i) (y i)), label_perm]
  simp

theorem intertwine (A : Matrix (Fin k) (Fin k) R) :
    words (a := a) A * fill = fill * Matrix.of (orbitEntry A) := by
  ext x t
  rw [entry, Matrix.mul_apply]
  simp [fill]

theorem orbit_mul (A B : Matrix (Fin k) (Fin k) R) (s t : Sym (Fin k) a) :
    orbitEntry (A * B) s t = ∑ u, orbitEntry A s u * orbitEntry B u t := by
  have eq : words (a := a) (A * B) * fill =
      fill * (Matrix.of (orbitEntry A) * Matrix.of (orbitEntry B)) := by
    rw [words_mul, Matrix.mul_assoc, intertwine B, ← Matrix.mul_assoc, intertwine,
      Matrix.mul_assoc]
  have h := congrArg (fun m : Matrix (Word k a) (Sym (Fin k) a) R => m (onto s).choose t) eq
  rw [entry, (onto s).choose_spec, Matrix.mul_apply] at h
  simpa [fill, (onto s).choose_spec, Matrix.mul_apply] using h

end Orbit

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Extend the arithmetic action to all square matrices. A rational
    frame in a moved lattice need not be unitary. -/
theorem frame_mul (A B : Mat D (E D)) :
    arithmeticSchur D (A * B) = arithmeticSchur D A * arithmeticSchur D B := by
  ext s t
  simp only [arithmeticSchur, Matrix.of_apply, Matrix.map_mul, orbit_mul,
    Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem frame_one : arithmeticSchur D 1 = 1 := by
  ext s t
  have h (τ : Label D) : (1 : Mat D (E D)).map (conjugateAt D τ) = 1 := by
    ext i j
    simp [Matrix.one_apply]
  simp only [arithmeticSchur, Matrix.of_apply, h, identity_orbit]
  by_cases eq : s = t
  · subst t; simp
  obtain ⟨τ, ne⟩ := Function.ne_iff.mp eq
  rw [Matrix.one_apply_ne eq]
  exact Finset.prod_eq_zero (mem_univ τ) (ite_eq_right ne)

def action (A : Mat D (E D)) := (arithmeticSchur D A).map (fixedLift D).toRingHom

theorem action_mul (A B : Mat D (E D)) :
    action D (A * B) = action D A * action D B := by
  rw [action, frame_mul, Matrix.map_mul]
  rfl

theorem action_one : action D 1 = 1 := by
  rw [action, frame_one]
  ext s t
  simp [Matrix.one_apply]

end Inequality.Ramification.Localize
end
