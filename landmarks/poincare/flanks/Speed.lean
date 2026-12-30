import Port

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

open scoped Topology

-- Equality at height zero alone does not control transverse derivatives.
theorem slopes (f : ℝ → ℝ) (u v : ℝ) (smooth : DifferentiableAt ℝ f 0)
    (right : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, f t = u * t)
    (left : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, f t = v * t) : u = v := by
  have affine (a : ℝ) : HasDerivAt (fun t : ℝ => a * t) a 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul a
  have pos : HasDerivWithinAt f u (Ici 0) 0 :=
    (affine u).hasDerivWithinAt.congr_of_eventuallyEq_of_mem right (by simp)
  have neg : HasDerivWithinAt f v (Iic 0) 0 :=
    (affine v).hasDerivWithinAt.congr_of_eventuallyEq_of_mem left (by simp)
  have d := smooth.hasDerivAt
  calc
    u = derivWithin f (Ici 0) 0 := (pos.derivWithin (uniqueDiffWithinAt_Ici _)).symm
    _ = deriv f 0 := d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)
    _ = derivWithin f (Iic 0) 0 := (d.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _)).symm
    _ = v := neg.derivWithin (uniqueDiffWithinAt_Iic _)

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

-- Test the local compatibility in any smooth transverse coordinate.
-- Positive time is on the core, negative time is on the cap.
theorem speed (w : Neck.S2) (γ : ℝ → E.capped.Carrier) (ψ : M.Carrier → ℝ)
    (u v : ℝ) (start : γ 0 = E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) w))
    (curve : ContMDiffAt 𝓘(ℝ) (𝓡 3) ∞ γ 0)
    (height : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ ψ (E.tubes.coreBoundarySphere (a, s) w).val)
    (core : ∀ᶠ t in 𝓝[Ici (0 : ℝ)] 0, ∃ p : E.tubes.core,
      γ t = E.capping.coreInclusion p ∧ ψ p.val = u * t)
    (cap : ∀ᶠ t in 𝓝[Iic (0 : ℝ)] 0, ∃ z : Shell, γ t = E.capping.cap (a, s) (ray z) ∧
      z.2.val = 1 + v * t ∧
      ψ (band E a (half E a s z)) = (if s then level s z.2 else -level s z.2) - 1)
    (join : Compatible E a s) : u = 4 / 3 * v := by
  obtain ⟨k, hk, fixed, radial⟩ := join w
  have hit : γ 0 ∈ k.source := start.symm ▸ hk
  have value : k (γ 0) = (E.tubes.coreBoundarySphere (a, s) w).val :=
    (congrArg k start).trans (fixed _ hk)
  have h := k.contMDiffOn_toFun.contMDiffAt (k.open_source.mem_nhds hit)
  have hψ : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ ψ (k (γ 0)) := by rw [value]; exact height
  have sm : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (ψ ∘ k ∘ γ) 0 :=
    hψ.comp 0 (h.comp 0 curve)
  have inside : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ k.source :=
    curve.continuousAt (k.open_source.mem_nhds hit)
  refine slopes _ u (4 / 3 * v)
    ((contMDiffAt_iff_contDiffAt.mp sm).differentiableAt (by simp)) ?_ ?_
  · filter_upwards [core, inside.filter_mono nhdsWithin_le_nhds] with t h h'
    obtain ⟨p, hp, eq⟩ := h
    change ψ (k (γ t)) = _
    rw [hp, fixed p (hp ▸ h'), eq]
  filter_upwards [cap, inside.filter_mono nhdsWithin_le_nhds] with t h h'
  obtain ⟨z, hz, r, eq⟩ := h
  change ψ (k (γ t)) = _
  rw [hz, radial z (hz ▸ h'), eq]
  cases s <;> simp [level, r] <;> ring

/-- info: 'Poincare.Flanks.speed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms speed

end Poincare.Flanks
