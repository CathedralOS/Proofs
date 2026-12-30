/- check.py supplies the translated Omega terms, their zeta specialization,
   and the pinned upstream statements before this challenge. -/
namespace OmegaProofs.Riemann

private theorem stripAt (strip : DirichletLZerosOnLine) (N : ℕ) [NeZero N]
    (χ : DirichletCharacter ℂ N) (s : ℂ)
    (lower : ¬ s.re ≤ 0) (upper : ¬ 1 ≤ s.re) :
    χ.LFunction s = 0 → s.re = 1 / 2 :=
  strip N χ s (lt_of_not_ge lower) (lt_of_not_ge upper)

theorem rightOfHalf (strip : DirichletLZerosOnLine) :
    DirichletLNonvanishingRightOfHalf := by
  intro N _ χ s above away zero
  exact Transported.right_of_half ℂ (DirichletCharacter ℂ N) False
    (fun z => z.re ≤ 0) (fun z => 1 ≤ z.re)
    (fun c z => c.LFunction z = 0) (fun z => z.re = 1 / 2)
    (fun z => 1 / 2 < z.re) (fun c z => c ≠ 1 ∨ z ≠ 1)
    (fun _ h => not_le_of_gt (lt_trans (by norm_num) h))
    (fun _ h => h.ne')
    (fun c _ exception hz h => c.LFunction_ne_zero_of_one_le_re exception h hz)
    (stripAt strip N) χ s above away zero

theorem primitiveStrip (strip : DirichletLZerosOnLine) :
    PrimitiveDirichletLZerosOnLine := by
  intro N _ χ prim s lower upper zero
  exact Transported.primitive_strip ℂ (DirichletCharacter ℂ N) False
    (fun z => z.re ≤ 0) (fun z => 1 ≤ z.re)
    (fun c z => c.LFunction z = 0) (fun z => z.re = 1 / 2)
    (fun c => c.IsPrimitive) (stripAt strip N)
    χ prim s (not_le_of_gt lower) (not_le_of_gt upper) zero

/-- The fourth component is exactly the unproved premise. -/
theorem endpoints (strip : DirichletLZerosOnLine) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  ⟨rhOfDirichletStrip strip, rhOfDirichletStrip strip, rightOfHalf strip,
    strip, primitiveStrip strip⟩

#print axioms Transported.right_of_half
#print axioms Transported.primitive_strip
#print axioms rightOfHalf
#print axioms primitiveStrip
#print axioms endpoints

end OmegaProofs.Riemann
