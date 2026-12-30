import Atlas

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

noncomputable local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- Keep the original parametrization up to and including the boundary.
theorem recap (x : State E) (e : End E) (hx : Good E x) (leaf : Active E x e) :
    let _ := atlas E (drop E x e) (preserved E x e hx leaf)
    ∃ g : ClosedCell 3 → stage E (drop E x e),
      ContMDiff (𝓡∂ 3) (𝓡 3) ∞ g ∧ Topology.IsEmbedding g ∧
      ∀ z, (g z).val = ball E e.1 (!e.2) z := by
  let y := drop E x e
  have hy := preserved E x e hx leaf
  let _ := atlas E y hy
  have := smooth E y hy
  let b := (e.1, !e.2)
  let j := E.capping.cap b
  have mem (z : ClosedCell 3) : ball E e.1 (!e.2) z ∈ stage E y := by
    rw [(surgery E x e hx leaf).target]
    exact Or.inr (mem_range_self z)
  let g : ClosedCell 3 → stage E y := fun z => ⟨_, mem z⟩
  have cg : Continuous g := (ball E e.1 (!e.2)).continuous.subtype_mk mem
  refine ⟨g, ?_, Topology.IsEmbedding.of_comp cg continuous_subtype_val
    (ball_emb E e.1 (!e.2)), fun _ => rfl⟩
  intro z
  have gone : e.1 ∈ y.1ᶜ := fun h => h.2 rfl
  have outside_cap : (g z).val ∈ outside E y y.1 := by
    rintro (out | bad)
    · exact Set.disjoint_left.mp (apart E y hy) (mem z) out
    exact Set.disjoint_left.mp (disjoint_blocks E y.1) bad (ball_mem E gone (!e.2) z)
  obtain ⟨k, hk, fit⟩ := patch E y _ (dst_emb E) _ (open_outside E y _)
    (right_mem E y) (right_range E y) (g z) outside_cap
  let a := chartAt Model (j z)
  let d := k.trans a
  have coord (w) (hw : g w ∈ k.source) : k (g w) = j w :=
    (dst_emb E).injective (fit (g w) hw)
  have hd : d ∈ basic E y := Or.inr ⟨k, fit, j z, rfl⟩
  have hz : g z ∈ d.source :=
    ⟨hk, show k (g z) ∈ a.source by rw [coord z hk]; exact mem_chart_source Model (j z)⟩
  have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d.symm (a (j z)) := by
    rw [← coord z hk]
    exact contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas hd) (d.map_source hz)
  have ha : ContMDiffAt (𝓡 3) (𝓡 3) ∞ a (j z) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (j z))
      (mem_chart_source Model (j z))
  apply (hinv.comp z (ha.comp z (E.capping.cap_embedding b).contMDiff.contMDiffAt)).congr_of_eventuallyEq
  filter_upwards [cg.continuousAt (d.open_source.mem_nhds hz)] with w hw
  change g w = d.symm (a (j w))
  rw [← coord w hw.1]
  exact (d.left_inv hw).symm

/-- info: 'Poincare.Patches.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smooth

/-- info: 'Poincare.Patches.recap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recap

end Poincare.Patches
