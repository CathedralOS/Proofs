import Restriction
import Reparametrize
import CollarSource.Topology.Manifold.HalfClosedInterval

namespace Poincare.Collars
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Reparametrize Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

noncomputable abbrev Side := Ico (0 : ℝ) (1 / 4)
noncomputable abbrev Strip := Neck.S2 × Side

attribute [local instance] Germ.length_pos
noncomputable local instance sideModel : ChartedSpace (EuclideanHalfSpace 1) Side :=
  Manifold.halfClosedIntervalChartedSpace Germ.length_pos.out
local instance sideSmooth : IsManifold (𝓡∂ 1) ∞ Side :=
  Manifold.halfClosedInterval_isManifold Germ.length_pos.out

noncomputable def closed (r : Side) : Germ.Interval :=
  ⟨r.val, r.property.1, r.property.2.le⟩

noncomputable def includeStrip := Prod.map (id : Neck.S2 → Neck.S2) closed

theorem smooth_closed : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ closed := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨continuous_subtype_val.subtype_mk _,
    (Manifold.isSmoothEmbedding_halfClosedInterval_inclusion Germ.length_pos.out).contMDiff⟩

theorem smooth_inclusion :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod (𝓡∂ 1)) ∞ includeStrip :=
  contMDiff_id.prodMap smooth_closed

noncomputable def readClosed := Prod.map (id : Neck.S2 → Neck.S2)
  (Subtype.val : Germ.Interval → ℝ)

noncomputable def readStrip := Prod.map (id : Neck.S2 → Neck.S2) (Subtype.val : Side → ℝ)

theorem smooth_read :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ readClosed :=
  contMDiff_id.prodMap contMDiff_subtypeVal_Icc

theorem read_rank (p : Strip) :
    Function.Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) readStrip p) := by
  have emb := Manifold.isSmoothEmbedding_halfClosedInterval_inclusion Germ.length_pos.out
  have immersion : Manifold.IsImmersion ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ readStrip :=
    Manifold.IsImmersion.id.prodMap emb.isImmersion
  exact immersion.mfderiv_injective (by simp) p

end Poincare.Collars
