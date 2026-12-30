import SchurAction

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix

variable {R S : Type} [CommSemiring R] [CommSemiring S] {k a : ℕ}

/-- Sum over the column orbit. A single representative of the row orbit
    suffices, so this formula never divides by an orbit size. -/
def orbitEntry (A : Matrix (Fin k) (Fin k) R) (s t : Sym (Fin k) a) : R :=
  ∑ y : Word k a, if label y = t then ∏ i, A ((onto s).choose i) (y i) else 0

theorem map_orbit (f : R →+* S) (A : Matrix (Fin k) (Fin k) R) (s t : Sym (Fin k) a) :
    f (orbitEntry A s t) = orbitEntry (A.map f) s t := by
  simp only [orbitEntry, map_sum, apply_ite f, map_prod, map_zero, Matrix.map_apply]

theorem scale_orbit (r : R) (A : Matrix (Fin k) (Fin k) R) (s t : Sym (Fin k) a) :
    orbitEntry (r • A) s t = r ^ a * orbitEntry A s t := by
  simp [orbitEntry, Finset.mul_sum, Finset.prod_mul_distrib]

theorem identity_orbit (s t : Sym (Fin k) a) :
    orbitEntry (1 : Matrix (Fin k) (Fin k) R) s t = if s = t then 1 else 0 := by
  unfold orbitEntry
  rw [Finset.sum_eq_single (onto s).choose]
  · simp [(onto s).choose_spec]
  · intro y _ ne
    obtain ⟨i, h⟩ := Function.ne_iff.mp ne
    rw [Finset.prod_eq_zero (f := fun j => (1 : Matrix (Fin k) (Fin k) R) ((onto s).choose j) (y j))
      (Finset.mem_univ i) (Matrix.one_apply_ne h.symm)]
    simp
  · simp

/-- Extract one entry directly from the intertwining equation in the
    unnormalized polynomial basis. -/
theorem orbit_eq_of_filling (g : unitaryGroup (Fin k) ℂ)
    (B : Matrix (Sym (Fin k) a) (Sym (Fin k) a) ℂ)
    (fill : (repeated a g).val * indicator label = indicator label * B)
    (s t : Sym (Fin k) a) : orbitEntry g.val s t = B s t := by
  have eq := congrArg (fun M : Matrix (Word k a) (Sym (Fin k) a) ℂ =>
    M (onto s).choose t) fill
  simp [Matrix.mul_apply, indicator, (onto s).choose_spec] at eq
  exact eq

end Inequality.Ramification.Symmetric
end
