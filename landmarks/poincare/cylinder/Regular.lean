import Axis

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient
variable (a : E.tubes.Index) (s : Bool)

noncomputable def undo (s : Bool) (t : Icc (-2 : ℝ) 2) : ℝ :=
  if s then 3 * t.val else -(3 * t.val)

theorem smooth_undo : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (undo s) := by
  have val : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (Subtype.val : Icc (-2 : ℝ) 2 → ℝ) :=
    contMDiff_subtypeVal_Icc
  cases s
  · exact (contMDiff_const.mul val).neg
  exact contMDiff_const.mul val

theorem regular_axis (p : CollarDomain) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1))
      (fun q : CollarDomain => (axial E a s q).val) p) := by
  let f : CollarDomain → Tube := fun q => (axial E a s q).val
  let g : Tube → Neck.S2 × ℝ := fun q => ((E.capping.attaching (a, s)).symm q.1, undo s q.2)
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ f :=
    ((E.capping.attaching (a, s)).contMDiff.comp contMDiff_fst).prodMk
      ((smooth_axis s).comp contMDiff_snd)
  have hg : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ g :=
    ((E.capping.attaching (a, s)).symm.contMDiff.comp contMDiff_fst).prodMk
      ((smooth_undo s).comp contMDiff_snd)
  have coord : g ∘ f = Prod.map id (Subtype.val : collarInterval → ℝ) := by
    funext q
    refine Prod.ext (Diffeomorph.symm_apply_apply _ _) ?_
    change undo s (axis s q.2) = q.2.val
    cases s <;> simp [undo, axis, signed] <;> ring
  have openMap : Manifold.IsImmersion ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ (g ∘ f) := by
    rw [coord]
    exact Manifold.IsImmersion.id.prodMap (Manifold.IsImmersion.of_opens collarInterval)
  have inj := openMap.mfderiv_injective (by simp) p
  rw [mfderiv_comp p (hg.mdifferentiable (by simp) (f p)) (hf.mdifferentiable (by simp) p)] at inj
  intro u v h
  exact inj (congrArg (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) g (f p)) h)

theorem regular_tube (p : CollarDomain) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (fun q : CollarDomain => band E a (axial E a s q)) p) := by
  let f : CollarDomain → Tube := fun q => (axial E a s q).val
  have hf : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞ f :=
    ((E.capping.attaching (a, s)).contMDiff.comp contMDiff_fst).prodMk
      ((smooth_axis s).comp contMDiff_snd)
  change Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) (E.tubes.tube a ∘ f) p)
  rw [mfderiv_comp p ((E.tubes.smooth a).contMDiff.mdifferentiable (by simp) (f p))
    (hf.mdifferentiable (by simp) p)]
  exact ((E.tubes.smooth a).isImmersion.mfderiv_injective (by simp) (f p)).comp
    (regular_axis E a s p)

end Poincare.Cylinder
