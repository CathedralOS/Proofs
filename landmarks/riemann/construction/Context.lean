/-- Fixed, independent of x and ε. In the arithmetic application these
are the parameter-dependent bound and the class number of the quadratic field. -/
structure Construction.Context where
  bound : Parameters → ℝ
  classes : Parameters → ℕ
  positive (P : Parameters) : 0 < classes P
