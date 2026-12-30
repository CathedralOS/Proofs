import Patches

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u

-- If the pullbacks of all the preferred charts are smooth charts,
-- the open identification is itself a diffeomorphism on its domain.
theorem identify {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace Model X] [IsManifold (𝓡 3) ∞ X]
    [TopologicalSpace Y] [ChartedSpace Model Y] [IsManifold (𝓡 3) ∞ Y]
    (k : OpenPartialHomeomorph X Y)
    (charts : ∀ q : Y, k.trans (chartAt Model q) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ X) :
    ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) X Y ∞, d.toOpenPartialHomeomorph = k := by
  have fwd : ContMDiffOn (𝓡 3) (𝓡 3) ∞ k k.source := by
    intro p hp
    let a := chartAt Model (k p)
    have ha := mem_chart_source Model (k p)
    have ha' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ a.symm (a (k p)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (k p))
        (a.map_source ha)
    have hb : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (k.trans a) p :=
      contMDiffAt_of_mem_maximalAtlas (charts (k p)) ⟨hp, ha⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (ha'.comp p hb).congr_of_eventuallyEq
    filter_upwards [(k.trans a).open_source.mem_nhds (show p ∈ (k.trans a).source from ⟨hp, ha⟩)] with w hw
    exact (a.left_inv hw.2).symm
  have back : ContMDiffOn (𝓡 3) (𝓡 3) ∞ k.symm k.target := by
    intro q hq
    let a := chartAt Model q
    have ha := mem_chart_source Model q
    have ha' : ContMDiffAt (𝓡 3) (𝓡 3) ∞ a q :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas q) ha
    have hb : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (k.trans a).symm (a q) := by
      apply contMDiffAt_symm_of_mem_maximalAtlas (charts q)
      exact ⟨a.map_source ha, show a.symm (a q) ∈ k.target by rw [a.left_inv ha]; exact hq⟩
    apply ContMDiffAt.contMDiffWithinAt
    apply (hb.comp q ha').congr_of_eventuallyEq
    filter_upwards [a.open_source.mem_nhds ha] with w hw
    exact congrArg k.symm (a.left_inv hw).symm
  exact ⟨⟨k.toPartialEquiv, k.open_source, k.open_target, fwd, back⟩, rfl⟩

end Poincare.Embedding
