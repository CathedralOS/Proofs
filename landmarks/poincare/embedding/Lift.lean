import Patches

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u

-- Pull back an immersion through a locally defined coordinate change.
-- The source may have boundary. Retain one complement for all points.
theorem lift {F H B X Y : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace B] [ChartedSpace H B]
    [TopologicalSpace X] [ChartedSpace Model X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [ChartedSpace Model Y] [IsManifold (𝓡 3) ∞ Y]
    {g : B → X} {j : B → Y}
    (hg : Topology.IsEmbedding g) (hj : Manifold.IsImmersion I (𝓡 3) ∞ j)
    (localize : ∀ z, ∃ k : PartialDiffeomorph (𝓡 3) (𝓡 3) X Y ∞,
      g z ∈ k.source ∧ j =ᶠ[𝓝 z] k ∘ g) :
    Manifold.IsSmoothEmbedding I (𝓡 3) ∞ g := by
  refine ⟨Manifold.IsImmersionOfComplement.isImmersion (F := hj.complement) ?_, hg⟩
  intro z
  obtain ⟨k, hk, eq⟩ := localize z
  let h := (hj.isImmersionOfComplement_complement z).congr_of_eventuallyEq eq
  let t : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Model ∞ :=
    ⟨h.codChart.toPartialEquiv, h.codChart.open_source, h.codChart.open_target,
      contMDiffOn_of_mem_maximalAtlas h.codChart_mem_maximalAtlas,
      contMDiffOn_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas⟩
  let c := k.trans t
  have hc : c.toOpenPartialHomeomorph ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X :=
    c.toOpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
      c.contMDiffOn_toFun c.contMDiffOn_invFun
  apply Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hg.continuous.continuousAt
    h.equiv h.domChart c.toOpenPartialHomeomorph h.mem_domChart_source
    ⟨hk, h.mem_codChart_source⟩ h.domChart_mem_maximalAtlas hc
  intro w hw
  exact h.writtenInCharts hw

end Poincare.Embedding
