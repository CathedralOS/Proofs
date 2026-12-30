/-- The weighted prime number theorem and the zero criterion now have proofs.
Only the two statements about one common family of numerical data remain. -/
theorem Criterion.fromArithmetic (A : Estimate.Admissible)
    (data : Estimate.Existence A) (star : Estimate.Star A) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromData A data star New.certifiedZeroCriterion

#print axioms Criterion.fromArithmetic
