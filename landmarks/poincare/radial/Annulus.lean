import Shell

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

-- Smoothness in the open annulus can be tested after forgetting the
-- open subtype. The cap boundary itself is handled separately.
theorem smooth_on_ring (f : ringDomain → ringDomain) (g : ℝ → ℝ)
    (hg : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ g)
    (eq : ∀ p, (f p).val = g ‖p.val‖ • (polar p).1.val) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
  have h : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val ∘ f) := by
    rw [show Subtype.val ∘ f = _ from funext eq]
    exact (hg.comp smooth_norm).smul (contMDiff_coe_sphere.comp smooth_direction)
  intro p
  rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
    ((Manifold.IsImmersion.of_opens (I := 𝓡 3) (n := ∞) ringDomain).isImmersionAt (f p))]
  exact ⟨(Topology.IsEmbedding.subtypeVal.continuous_iff.mpr h.continuous).continuousAt, h p⟩

variable (v : Speed)

theorem annulus_diffeo :
    ∃ d : ringDomain ≃ₘ⟮𝓡 3, 𝓡 3⟯ ringDomain, ∀ p, polar (d p) = slide v (polar p) := by
  choose f hf using slides v
  choose g hg using returns v
  let d : ringDomain ≃ ringDomain := ⟨f, g, fun p => polar_inj (by rw [hg, hf,
    Homeomorph.symm_apply_apply]), fun p => polar_inj (by rw [hf, hg, Homeomorph.apply_symm_apply])⟩
  refine ⟨⟨d, ?_, ?_⟩, hf⟩
  · refine smooth_on_ring f (profile v) (profile v).contMDiff ?_
    intro p
    rw [← recover (f p), hf]
    rfl
  refine smooth_on_ring g (profile v).symm (profile v).symm.contMDiff ?_
  intro p
  rw [← recover (g p), hg]
  rfl

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem through (a : E.tubes.Index) (s : Bool) (x : State E) (hx : Good E x)
    (active : a ∈ x.1) (f : ringDomain → stage E x)
    (formula : ∀ p, (f p).val = side E a s (slide v (polar p))) :
    let _ := Patches.atlas E x hx
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
  let _ := Patches.atlas E x hx
  obtain ⟨d, eq⟩ := annulus_diffeo v
  have hd := Flanks.regular E a s x hx active (f ∘ d.symm) (fun p => by
    change (f (d.symm p)).val = _
    rw [formula, ← eq, Diffeomorph.apply_symm_apply])
  intro _ p
  have id : (f ∘ d.symm) ∘ d = f := by
    funext q
    simp only [Function.comp_apply, Diffeomorph.symm_apply_apply]
  have h := (d.isLocalDiffeomorph p).comp (𝓡 3) _ (hd _)
  exact id ▸ h

end Poincare.Radial
