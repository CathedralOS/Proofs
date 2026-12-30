/- check.py inserts the pinned statements and both translated proofs. -/
namespace Reflection

theorem fromHalfPlane (h : DirichletLNonvanishingRightOfHalf) : PrimitiveBound := by
  intro M _ ψ _ s above lt
  exact h M ψ s above (.inr fun e => lt.ne (by rw [e, Complex.one_re]))

theorem allCharacters (h : PrimitiveBound) : DirichletLZerosOnLine :=
  fun _ _ χ => strip h χ

theorem equivalent : PrimitiveBound ↔ DirichletLNonvanishingRightOfHalf :=
  ⟨fun h => OmegaProofs.Riemann.rightOfHalf (allCharacters h), fromHalfPlane⟩

theorem endpoints (h : PrimitiveBound) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  OmegaProofs.Riemann.endpoints (allCharacters h)

#print axioms equivalent
#print axioms endpoints

end Reflection
