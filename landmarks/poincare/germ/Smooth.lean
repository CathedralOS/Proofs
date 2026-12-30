import Map

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

noncomputable local instance cell (m : ℕ) :
    ChartedSpace (EuclideanHalfSpace (m + 1)) (ClosedCell (m + 1)) :=
  Handle.closedCellChartedSpaceSucc m

noncomputable local instance cell3 : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

theorem cap_smooth (q : CollarDomain) (h : q.2.val < 0) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (paste E a s v) q := by
  have neg : ∀ᶠ p in 𝓝 q, p.2.val < 0 :=
    (continuous_subtype_val.comp continuous_snd).continuousAt (gt_mem_nhds h)
  have inner : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ (ray ∘ shellPoint) q := by
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
      ((Manifold.isSmoothEmbedding_closedCell_inclusion 2).isImmersion.isImmersionAt _)]
    refine ⟨(ray.continuous.comp continuous_shell).continuousAt, ?_⟩
    apply (contMDiff_rad q).congr_of_eventuallyEq
    filter_upwards [neg] with p hp
    change (shellPoint p).2.val • p.1.val = (1 + p.2.val) • p.1.val
    rw [on_cap _ hp.le]
  apply (((E.capping.cap_embedding (a, s)).contMDiff _).comp q inner).congr_of_eventuallyEq
  filter_upwards [neg] with p hp
  exact at_cap E a s v p hp.le

local instance : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
local instance : IsManifold (𝓡∂ 3) ∞ E.tubes.core := E.capping.coreSmooth

theorem core_smooth (q : CollarDomain) (h : 0 < q.2.val) :
    ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (paste E a s v) q := by
  have pos : ∀ᶠ p in 𝓝 q, 0 < p.2.val :=
    (continuous_subtype_val.comp continuous_snd).continuousAt (lt_mem_nhds h)
  have inner : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡∂ 3) ∞ (liftCore E a s v) q := by
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
      (E.capping.core_induced.isImmersion.isImmersionAt _)]
    refine ⟨(continuous_lift E a s v).continuousAt, ?_⟩
    apply ((Radial.regular E a s v).contMDiff q).congr_of_eventuallyEq
    filter_upwards [pos] with p hp
    exact on_core E a s v p hp.le
  apply ((E.capping.core_embedding.contMDiff _).comp q inner).congr_of_eventuallyEq
  filter_upwards [pos] with p hp
  exact at_core E a s v p hp.le

def SmoothSeam : Prop :=
  ∀ p : Neck.S2, ContMDiffAt ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
    (paste E a s v) (p, Radial.zero)

theorem smooth (seam : SmoothSeam E a s v) :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (paste E a s v) := by
  intro q
  rcases lt_trichotomy q.2.val 0 with h | h | h
  · exact cap_smooth E a s v q h
  · have same : q = (q.1, Radial.zero) := Prod.ext rfl (Subtype.ext h)
    exact same.symm ▸ seam q.1
  exact core_smooth E a s v q h

end Poincare.Germ
