import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
Statement checks and conditional reductions only. The geometric inputs below
are hypotheses. See README.md for the original statements and version pins.
-/
namespace Poincare
open scoped Manifold ContDiff ContinuousMap
universe u

abbrev Model := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

def Smooth : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ Sphere)

def Topological : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M]
    [T2Space M] [CompactSpace M] [SimplyConnectedSpace M], Nonempty (M ≃ₜ Sphere)

def Smoothing : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model M],
    ∃ C : ChartedSpace Model M, letI := C; IsManifold (𝓡 3) ∞ M

theorem topological_of_smooth (smoothing : Smoothing.{u}) (smooth : Smooth.{u}) :
    Topological.{u} := by
  intro M _ _ _ _ _
  obtain ⟨C, hC⟩ := smoothing M
  let := C
  let : IsManifold (𝓡 3) ∞ M := hC
  obtain ⟨f⟩ := smooth M
  exact ⟨f.toHomeomorph⟩

-- MathDB's problem 316224 fixes M : Type and starts from a homotopy equivalence.
def MathDB : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Model M],
    M ≃ₕ Sphere → Nonempty (M ≃ₜ Sphere)

theorem mathDB_of_topological (topological : Topological.{0})
    (compact : ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace Model M],
      M ≃ₕ Sphere → CompactSpace M)
    (sphereSimplyConnected : SimplyConnectedSpace Sphere) : MathDB := by
  intro M _ _ _ e
  let : CompactSpace M := compact M e
  let : SimplyConnectedSpace M := e.simplyConnectedSpace
  exact topological M

#print axioms topological_of_smooth
#print axioms mathDB_of_topological
end Poincare
