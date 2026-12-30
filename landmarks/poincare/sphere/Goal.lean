namespace Poincare
open scoped ContinuousMap

theorem sphere : SimplyConnectedSpace Sphere :=
  DifferentialGeometry.Topology.simplyConnectedSpace_sphere_of_two_le (k := 3) (by decide)

theorem mathDB_of_compactness (topological : Topological.{0})
    (compact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Model M],
      M ≃ₕ Sphere → CompactSpace M) : MathDB :=
  mathDB_of_topological topological compact sphere

#print axioms Transported.avoid
#print axioms sphere
#print axioms mathDB_of_compactness
end Poincare
