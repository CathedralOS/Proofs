import Mathlib.NumberTheory.LSeries.Nonvanishing

namespace OmegaProofs.Riemann

/- Interpret the strict propositions of from_strip.omg in Prop. The
   contradiction result F is still arbitrary, as in the Omega proof. -/
theorem excludeBoundary (Boundary Trivial F : Prop)
    (classify : Boundary → Trivial) (nontrivial : Trivial → F)
    (onBoundary : Boundary) : F :=
  nontrivial (classify onBoundary)

theorem fromStrip {Point : Type*} {Character : Type*}
    (F : Prop) (modOne : Character)
    (zetaZero trivial nonpositive atLeastOne : Point → Prop)
    (lZero : Character → Point → Prop) (onLine : Point → Prop)
    (left : ∀ s, zetaZero s → nonpositive s → trivial s)
    (right : ∀ s, zetaZero s → atLeastOne s → F)
    (specialize : ∀ s, zetaZero s → lZero modOne s)
    (strip : ∀ c s, (nonpositive s → F) → (atLeastOne s → F) → lZero c s → onLine s)
    (s : Point) (zero : zetaZero s) (nontrivial : trivial s → F) : onLine s :=
  strip modOne s
    (excludeBoundary (nonpositive s) (trivial s) F (left s zero) nontrivial)
    (right s zero) (specialize s zero)

end OmegaProofs.Riemann

/-- The all-character strip statement already gives the zeta conclusion
at modulus one. Mathlib handles the boundaries and the trivial zeros. -/
theorem rhOfDirichletStrip
    (strip : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    RiemannHypothesis := by
  intro s zero nontrivial _
  refine OmegaProofs.Riemann.fromStrip
    (Character := Σ n : ℕ+, DirichletCharacter ℂ n.val)
    False ⟨1, 1⟩ (fun z : ℂ => riemannZeta z = 0)
    (fun z => ∃ n : ℕ, z = -2 * (n + 1))
    (fun z => z.re ≤ 0) (fun z => 1 ≤ z.re)
    (fun c z => DirichletCharacter.LFunction c.2 z = 0)
    (fun z => z.re = 1 / 2)
    (fun _ hz h => (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz)
    (fun _ hz h => riemannZeta_ne_zero_of_one_le_re h hz)
    ?_ ?_ s zero nontrivial
  · intro z hz
    change DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) z = 0
    simpa using hz
  · intro c z pos lt
    have : NeZero c.1.val := ⟨c.1.property.ne'⟩
    exact strip c.1.val c.2 z (lt_of_not_ge pos) (lt_of_not_ge lt)

#print axioms OmegaProofs.Riemann.fromStrip
#print axioms rhOfDirichletStrip
