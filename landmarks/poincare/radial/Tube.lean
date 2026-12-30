import Bicollar

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

theorem smooth_height : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ (height s v) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  have val : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : collarInterval → ℝ) :=
    contMDiff_subtype_val
  have scaled : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : collarInterval => 1 + v.val * t.val) :=
    contMDiff_const.add (contMDiff_const.mul val)
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t => (height s v t).val) := by
    cases s
    · exact scaled.neg
    exact scaled
  exact ⟨h.continuous.subtype_mk (fun t => (height s v t).property), h⟩

noncomputable def undo_height (t : Icc (-2 : ℝ) 2) :=
  ((if s then t.val else -t.val) - 1) / v.val

theorem smooth_undo_height : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (undo_height s v) := by
  have val : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) :=
    contMDiff_subtypeVal_Icc
  cases s
  · exact (val.neg.sub contMDiff_const).div_const _
  exact (val.sub contMDiff_const).div_const _

theorem regular :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ (original E a s v) := by
  let f := tube E a s v
  let g : Tube → Neck.S2 × ℝ :=
    fun q => ((E.capping.attaching (a, s)).symm q.1, undo_height s v q.2)
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ f :=
    ((E.capping.attaching (a, s)).contMDiff.comp contMDiff_fst).prodMk
      ((smooth_height s v).comp contMDiff_snd)
  have hg : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ g :=
    ((E.capping.attaching (a, s)).symm.contMDiff.comp contMDiff_fst).prodMk
      ((smooth_undo_height s v).comp contMDiff_snd)
  have coord : g ∘ f = Prod.map id (Subtype.val : collarInterval → ℝ) := by
    funext q
    refine Prod.ext (Diffeomorph.symm_apply_apply _ _) ?_
    change undo_height s v (height s v q.2) = q.2.val
    cases s <;> simp [undo_height, height, v.property.1.ne']
  have immersion : Manifold.IsImmersion ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (g ∘ f) := by
    rw [coord]
    exact Manifold.IsImmersion.id.prodMap (Manifold.IsImmersion.of_opens collarInterval)
  refine Manifold.isLocalDiffeomorph_of_injective_mfderiv (E.tubes.tube a ∘ f)
    ((E.tubes.smooth a).contMDiff.comp hf) ?_ (by simp [Module.finrank_prod])
  intro p
  have inj := immersion.mfderiv_injective (by simp) p
  rw [mfderiv_comp p (hg.mdifferentiable (by simp) _) (hf.mdifferentiable (by simp) _)] at inj
  rw [mfderiv_comp p ((E.tubes.smooth a).contMDiff.mdifferentiable (by simp) _)
    (hf.mdifferentiable (by simp) _)]
  apply ((E.tubes.smooth a).isImmersion.mfderiv_injective (by simp) _).comp
  intro u w h
  exact inj (congrArg (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) g (f p)) h)

end Poincare.Radial
