import MetricSeed
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/- Pointwise analogue of TensorInner/Tensor0S/Coordinates/MetricComparison.lean:767
   using Mathlib's RiemannianBundle instances. -/
namespace Poincare.Width
open DifferentialGeometry
open scoped Manifold ContDiff Bundle

theorem pointwise_frame {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : SmoothRiemannianMetric (𝓡 3) M) (x : M) :
    ∃ b : Module.Basis (Fin 3) ℝ (TangentSpace (𝓡 3) x),
      ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 := by
  let _ : Bundle.RiemannianBundle (fun y : M => TangentSpace (𝓡 3) y) :=
    ⟨g.toRiemannianMetric⟩
  have rank : Module.finrank ℝ (TangentSpace (𝓡 3) x) = 3 :=
    finrank_euclideanSpace_fin
  let b := (stdOrthonormalBasis ℝ (TangentSpace (𝓡 3) x)).reindex (finCongr rank)
  exact ⟨b.toBasis, fun i j => b.inner_eq_ite i j⟩

end Poincare.Width
