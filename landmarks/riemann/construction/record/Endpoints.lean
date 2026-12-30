/-- Bounds required of the actual sums over places, before projection. -/
def Projection.Systems [Construction.Fields] : Prop :=
  ∀ {P : New.Parameters} (D : New.Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : Inequality.System s t),
      W.Bounds D.b (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

/-- The constructed record supplies the weights and levels for the same
projected system, whose remainder and population are proved equal. -/
theorem Projection.systems [F : Construction.Fields] (bounds : Projection.Systems) :
    Inequality.Bounds (Construction.Support F.context) := by
  intro P d support large
  obtain ⟨D, rfl⟩ := Projection.realize P d support
  rw [Projection.remainder, Projection.population]
  exact bounds D large

theorem Criterion.fromRecord [Construction.Fields] (bound : Projection.Main) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromArithmetic Projection.Realized (Projection.joint bound).1 (Projection.joint bound).2

theorem Criterion.fromRealizedSystems [F : Construction.Fields] (bounds : Projection.Systems) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromSystems F.context (Projection.systems bounds)
