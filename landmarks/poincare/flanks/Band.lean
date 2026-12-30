import Radius

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

theorem smooth_position : ContMDiff (𝓡 3) (𝓡∂ 1) ∞
    (fun p : ringDomain => position s (polar p).2) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  have h : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : ringDomain => 4 * ‖p.val‖ - 1) :=
    (contMDiff_const.mul smooth_norm).sub contMDiff_const
  have m : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (fun p : ringDomain => level s (polar p).2) := by
    cases s
    · exact h.neg.div_const 3
    exact h.div_const 3
  exact ⟨m.continuous.subtype_mk (fun p => (position s (polar p).2).property), m⟩

noncomputable def tubePoint (p : ringDomain) : Tube := (half E a s (polar p)).val

theorem smooth_point : ContMDiff (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) ∞ (tubePoint E a s) :=
  ((E.capping.attaching (a, s)).contMDiff.comp smooth_direction).prodMk (smooth_position s)

noncomputable def retreat (z : Tube) : Model :=
  ((undo s z.2 + 1) / 4) • ((E.capping.attaching (a, s)).symm z.1).val

theorem smooth_retreat : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (retreat E a s) := by
  have t : ContMDiff ((𝓡 2).prod (𝓡∂ 1)) 𝓘(ℝ) ∞
      (fun z : Tube => (undo s z.2 + 1) / 4) :=
    (((smooth_undo s).comp contMDiff_snd).add contMDiff_const).div_const 4
  exact t.smul (contMDiff_coe_sphere.comp
    ((E.capping.attaching (a, s)).symm.contMDiff.comp contMDiff_fst))

theorem inverse_level (r : Radius) : (undo s (position s r) + 1) / 4 = r.val := by
  cases s <;> simp [undo, position, level] <;> ring

theorem back : retreat E a s ∘ tubePoint E a s = Subtype.val := by
  funext p
  change ((undo s (position s (polar p).2) + 1) / 4) •
    ((E.capping.attaching (a, s)).symm (E.capping.attaching (a, s) (polar p).1)).val = p.val
  rw [inverse_level, Diffeomorph.symm_apply_apply]
  exact recover p

theorem regular_point (p : ringDomain) :
    Function.Injective (mfderiv (𝓡 3) ((𝓡 2).prod (𝓡∂ 1)) (tubePoint E a s) p) := by
  have inj := (Manifold.IsImmersion.of_opens (I := (𝓡 3)) (n := ∞) ringDomain).mfderiv_injective
    (by simp) p
  rw [← back E a s, mfderiv_comp p ((smooth_retreat E a s).mdifferentiable (by simp) _)
    ((smooth_point E a s).mdifferentiable (by simp) _)] at inj
  intro u v h
  exact inj (congrArg (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (retreat E a s) (tubePoint E a s p)) h)

end Poincare.Flanks
