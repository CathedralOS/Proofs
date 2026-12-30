import Transfer
import Half
import Smooth

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

theorem recover_rank {A B C : Type u} (j : A → B) (f : B → C) (h : A → C)
    (surj : Function.Surjective j) (chain : ∀ a, h a = f (j a))
    (inj : Function.Injective h) : Function.Injective f := by
  choose lift sec using surj
  intro x y hxy
  exact Transported.transfer_rank A B C j lift f h Eq Eq sec chain
    (fun _ _ e => congrArg f e) (fun _ _ _ a b => a.trans b) (fun _ _ e => e.symm)
    Eq (fun _ _ e => inj e)
    (fun a b e => (sec a).symm.trans ((congrArg j e).trans (sec b))) x y hxy

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

local instance : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
local instance : IsManifold (𝓡∂ 3) ∞ E.tubes.core := E.capping.coreSmooth
attribute [local instance] length_pos

noncomputable def retained := liftCore E a s v ∘ includeHalf

theorem retained_core : (Subtype.val : E.tubes.core → M.Carrier) ∘ retained E a s v =
    Radial.original E a s v ∘ includeHalf :=
  funext fun p => on_core E a s v _ p.2.property.1

theorem smooth_retained :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡∂ 3) ∞ (retained E a s v) := by
  intro p
  rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
    (E.capping.core_induced.isImmersion.isImmersionAt _), retained_core]
  exact ⟨((continuous_lift E a s v).comp smooth_include.continuous).continuousAt,
    ((Radial.regular E a s v).contMDiff.comp smooth_include) p⟩

theorem half_injective (p : Half) :
    Function.Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3)
      (paste E a s v ∘ includeHalf) p) := by
  have h : Function.Injective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3)
      (Radial.original E a s v ∘ includeHalf) p) := by
    rw [mfderiv_comp p ((Radial.regular E a s v).contMDiff.mdifferentiable (by simp) _)
      (smooth_include.mdifferentiable (by simp) _)]
    exact (((Radial.regular E a s v _).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      (full_rank p).1)
  have hr := (smooth_retained E a s v).mdifferentiable (by simp) p
  rw [← retained_core, mfderiv_comp p
    (E.capping.core_induced.contMDiff.mdifferentiable (by simp) _) hr] at h
  have eq : paste E a s v ∘ includeHalf =
      E.capping.coreInclusion ∘ retained E a s v :=
    funext fun q => at_core E a s v _ q.2.property.1
  rw [eq, mfderiv_comp p (E.capping.core_embedding.contMDiff.mdifferentiable (by simp) _) hr]
  apply (E.capping.core_embedding.isImmersion.mfderiv_injective (by simp) _).comp
  intro u w he
  exact h (congrArg (mfderiv (𝓡∂ 3) (𝓡 3)
    (Subtype.val : E.tubes.core → M.Carrier) (retained E a s v p)) he)

theorem seam_injective (seam : SmoothSeam E a s v) (p : Neck.S2) :
    Function.Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3)
      (paste E a s v) (p, Radial.zero)) := by
  let z : Half := (p, ⟨0, by constructor <;> norm_num⟩)
  refine recover_rank _ _ _ (full_rank z).2 ?_ (half_injective E a s v z)
  rw [mfderiv_comp z ((smooth E a s v seam).mdifferentiable (by simp) _)
    (smooth_include.mdifferentiable (by simp) z)]
  exact fun _ => rfl

end Poincare.Germ
