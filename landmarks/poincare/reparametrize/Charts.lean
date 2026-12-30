import Transition

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

theorem rad_zero (p : Neck.S2) : rad (p, Radial.zero) = p.val := by
  change (1 + (0 : ℝ)) • p.val = p.val
  rw [add_zero, one_smul]

theorem rad_cap (q : CollarDomain) (h : q.2.val ≤ 0) :
    rad q = (ray (shellPoint q)).val := by
  change (1 + q.2.val) • q.1.val = (shellPoint q).2.val • q.1.val
  rw [on_cap q h]

-- Two independent one-sided extensions. No agreement between their
-- transverse derivatives is required.
structure Charts where
  K : PartialDiffeomorph (𝓡 3) (𝓡 3) Space E.capped.Carrier ∞
  B : PartialDiffeomorph (𝓡 3) (𝓡 3) Space E.capped.Carrier ∞
  shell : K.source ⊆ range rad
  rimK : Metric.sphere 0 1 ⊆ K.source
  rimB : Metric.sphere 0 1 ⊆ B.source
  core : ∀ q : CollarDomain, rad q ∈ K.source → 0 ≤ q.2.val →
    K (rad q) = E.capping.coreInclusion (liftCore E a s Radial.unit q)
  cap : ∀ x : ClosedCell 3, x.val ∈ B.source → B x.val = E.capping.cap (a, s) x

variable (c : Charts E a s)

theorem agree (p : Neck.S2) : c.K p.val = c.B p.val := by
  let q : CollarDomain := (p, Radial.zero)
  have val : rad q = p.val := rad_zero p
  have hit : rad q ∈ c.K.source := val.symm ▸ c.rimK p.property
  have eq := c.core q hit le_rfl
  have z : (ray (shellPoint q)).val = p.val := (rad_cap q le_rfl).symm.trans val
  have whereB : (ray (shellPoint q)).val ∈ c.B.source := z.symm ▸ c.rimB p.property
  rw [val, contact E a s Radial.unit q rfl, ← c.cap _ whereB, z] at eq
  exact eq

noncomputable def transition := c.K.trans c.B.symm

theorem source : Metric.sphere 0 1 ⊆ (transition E a s c).source := by
  intro x hx
  refine ⟨c.rimK hx, ?_⟩
  change c.K x ∈ c.B.target
  rw [show c.K x = c.B x from agree E a s c ⟨x, hx⟩]
  exact c.B.toPartialEquiv.map_source (c.rimB hx)

theorem pointwise : EqOn (transition E a s c) id (Metric.sphere 0 1) := by
  intro x hx
  change c.B.symm (c.K x) = x
  rw [show c.K x = c.B x from agree E a s c ⟨x, hx⟩]
  exact c.B.toPartialEquiv.left_inv (c.rimB hx)

end Poincare.Reparametrize
