/-- Supply the weighted prime number theorem for the actual remainder. -/
theorem Criterion.fromData (A : Estimate.Admissible)
    (data : Estimate.Existence A) (star : Estimate.Star A)
    (criterion : New.ZeroCriterion) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromScales A data star Remainder.primeNumber criterion

#print axioms Criterion.fromData
