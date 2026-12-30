/-- One common family of constructed scales. The remaining hypothesis must
supply the short forms, dimension, index and long-form estimates on that
family with the actual prime remainder. -/
theorem Criterion.fromSystems (C : Construction.Context)
    (systems : Inequality.Bounds (Construction.Support C)) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromArithmetic (Inequality.large (Construction.Support C))
    (Inequality.existsLarge (Construction.available C)) (Inequality.star systems)

#print axioms Criterion.fromSystems
