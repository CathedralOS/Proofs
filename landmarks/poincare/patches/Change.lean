import Prune

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

local instance : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
local instance : IsManifold (𝓡∂ 3) ∞ E.tubes.core := E.capping.coreSmooth

-- An overlap may be disconnected. Identify its two copies pointwise
-- in the adjunction space and factor both transition maps through the core.
theorem change (U : TopologicalSpace.Opens M.Carrier)
    (V : TopologicalSpace.Opens E.capped.Carrier)
    (same : src E '' (U : Set _) = dst E '' (V : Set _)) :
    ∃ f : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ V, ∀ x : U, src E x.val = dst E (f x).val := by
  let left := (src_emb E).homeomorphImage (U : Set _)
  let right := (dst_emb E).homeomorphImage (V : Set _)
  let f : U ≃ₜ V := (left.trans (Homeomorph.setCongr same)).trans right.symm
  have eq (x : U) : src E x.val = dst E (f x).val := by
    have h : right (f x) = Homeomorph.setCongr same (left x) :=
      right.apply_symm_apply _
    exact congrArg Subtype.val h.symm
  choose i first second using fun x => (Prune.mixed E _ _).mp (eq x)
  let v := (Subtype.val : E.tubes.core → M.Carrier)
  have hi : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ i := by
    have src_eq : v ∘ i = Subtype.val := funext first
    intro x
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := v)
      (E.capping.core_induced.isImmersion.isImmersionAt (i x)), src_eq]
    refine ⟨?_, (contMDiff_subtype_val (I := 𝓡 3) (U := U)).contMDiffAt⟩
    have ci : Continuous i := Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
      (show Continuous (v ∘ i) by rw [src_eq]; exact continuous_subtype_val)
    exact ci.continuousAt
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff V f).mp
    rw [show Subtype.val ∘ f = E.capping.coreInclusion ∘ i from (funext second).symm]
    exact E.capping.core_embedding.contMDiff.comp hi
  let j := i ∘ f.symm
  have hj : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ j := by
    have dst_eq : E.capping.coreInclusion ∘ j = Subtype.val := funext fun y =>
      (second (f.symm y)).trans (congrArg Subtype.val (f.apply_symm_apply y))
    intro y
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := E.capping.coreInclusion)
      (E.capping.core_embedding.isImmersion.isImmersionAt (j y)), dst_eq]
    exact ⟨(hi.continuous.comp f.symm.continuous).continuousAt,
      (contMDiff_subtype_val (I := 𝓡 3) (U := V)).contMDiffAt⟩
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ f.symm := by
    apply (ContMDiff.subtypeVal_comp_iff U f.symm).mp
    rw [show Subtype.val ∘ f.symm = v ∘ j from funext fun y => (first (f.symm y)).symm]
    exact E.capping.core_induced.contMDiff.comp hj
  exact ⟨⟨f.toEquiv, hf, hg⟩, eq⟩

end Poincare.Patches
