import Chart

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

noncomputable def affine : Speed := ⟨4/3, by norm_num, le_rfl⟩
noncomputable def unit : Speed := ⟨1, by norm_num, by norm_num⟩

-- A port can be handled by a two-sided collar or by a direct
-- extension of the rescaled annulus across the unchanged core.
def FitsAtSpeed : Prop :=
  ∀ w : Neck.S2, ∃ k : PartialDiffeomorph (𝓡 3) (𝓡 3) E.capped.Carrier M.Carrier ∞,
    E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) w) ∈ k.source ∧
    ∀ p ∈ k.source, ∀ q, Paired E a s v p q → k p = q

theorem fits_of_bicollar (join : Bicollar E a s v) : FitsAtSpeed E a s v := by
  intro w
  obtain ⟨k, hk, f⟩ := matching E a s v join w
  exact ⟨k, hk, fun p h _ => unique E a s v (f p h)⟩

theorem affine_id (z : Shell) : slide affine z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change adjust affine z.2.val = z.2.val
  unfold adjust gain
  norm_num [affine]

theorem fits_of_compatible (h : Compatible E a s) : FitsAtSpeed E a s affine := by
  intro w
  obtain ⟨k, hk, f, g⟩ := h w
  refine ⟨k, hk, ?_⟩
  rintro p hp q (⟨b, rfl, rfl⟩ | ⟨z, rfl, rfl⟩)
  · exact f b hp
  rw [affine_id]
  exact g z hp

theorem unit_height (s : Bool) (z : Shell) (h : 3 / 4 ≤ z.2.val) :
    level s (slide unit z).2 = if s then z.2.val else -z.2.val := by
  rw [adjusted_level _ _ _ h]
  simp [unit]

end Poincare.Radial
