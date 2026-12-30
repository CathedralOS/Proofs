import Lift
import Coordinates

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (x : State E)

noncomputable local instance ballCharts : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- This also applies to balls installed at previous cuts, as long as
-- they still lie on a retained component.
theorem installed (hx : Good E x) (a : E.tubes.Index) (s : Bool) (gone : a ∉ x.1)
    (g : ClosedCell 3 → stage E x) (eq : ∀ z, (g z).val = ball E a s z) :
    let _ := Patches.atlas E x hx
    Manifold.IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ g := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  have emb : Topology.IsEmbedding (Subtype.val ∘ g) := by
    rw [show Subtype.val ∘ g = ball E a s from funext eq]
    exact ball_emb E a s
  have cg : Continuous g := Topology.IsEmbedding.subtypeVal.continuous_iff.mpr emb.continuous
  apply lift (Topology.IsEmbedding.of_comp cg continuous_subtype_val emb)
    (E.capping.cap_embedding (a, s)).isImmersion
  intro z
  have in_cap : (g z).val ∈ outside E x x.1 := by
    rintro (out | bad)
    · exact Set.disjoint_left.mp (apart E x hx) (g z).property out
    rw [eq z] at bad
    exact Set.disjoint_left.mp (disjoint_blocks E x.1) bad (ball_mem E (D := x.1ᶜ) gone s z)
  obtain ⟨d, hd, fit⟩ := capped E x hx (g z) in_cap
  refine ⟨d, hd, ?_⟩
  filter_upwards [cg.continuousAt (d.open_source.mem_nhds hd)] with w hw
  exact (dst_emb E).injective ((eq w).symm.trans (fit _ hw).symm)

-- An inactive cap stays in the stage while its label is retained.
theorem retained (hx : Good E x) (a : E.tubes.Index) (s : Bool) (gone : a ∉ x.1)
    (keep : vertex E a s ∈ x.2) :
    let _ := Patches.atlas E x hx
    ∃ g : ClosedCell 3 → stage E x,
      Manifold.IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ g ∧ ∀ z, (g z).val = ball E a s z := by
  have mem (z : ClosedCell 3) : ball E a s z ∈ stage E x := by
    have hv : ConnectedComponents.mk (E.capping.cap (a, s) z) ∈ x.2 := by
      rw [cap_vertex]; exact keep
    exact Or.inl ⟨_, ⟨hv, Or.inr (mem_iUnion.mpr
      ⟨⟨a, gone⟩, mem_iUnion.mpr ⟨s, mem_range_self z⟩⟩)⟩, rfl⟩
  let g : ClosedCell 3 → stage E x := fun z => ⟨_, mem z⟩
  exact ⟨g, installed E x hx a s gone g (fun _ => rfl), fun _ => rfl⟩

theorem replacement (e : End E) (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∃ g : ClosedCell 3 → stage E (drop E x e),
      Manifold.IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ g ∧
      ∀ z, (g z).val = ball E e.1 (!e.2) z :=
  retained E _ (preserved E x e hx leaf) _ _ (fun h => h.2 rfl) (far E x e hx leaf)

/-- info: 'Poincare.Embedding.replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms replacement

end Poincare.Embedding
