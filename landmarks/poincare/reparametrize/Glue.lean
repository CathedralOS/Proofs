import Sides

namespace Poincare.Reparametrize
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

abbrev LocalChange := PartialDiffeomorph (𝓡 3) (𝓡 3) Space Space ∞

def Extends (d : Change) (F : LocalChange) : Prop :=
  ∀ p : Neck.S2, ∀ᶠ x in 𝓝 p.val, d.φ x = F x

-- Only the endpoint of the desired sphere isotopy is needed.
def Extension : Prop :=
  ∀ F : LocalChange, Metric.sphere 0 1 ⊆ F.source →
    EqOn F id (Metric.sphere 0 1) →
    MapsTo F ((Metric.ball 0 1)ᶜ ∩ F.source) (Metric.ball 0 1)ᶜ →
    ∃ d : Change, Extends d F

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (changes : E.tubes.Boundary → Change)
variable (a : E.tubes.Index) (s : Bool) (c : Charts E a s)

theorem on_ball (extend : Extends (changes (a, s)) (transition E a s c))
    (p : Neck.S2) :
    ∀ᶠ q in 𝓝 (p, Radial.zero),
      rad q ∈ (transition E a s c).source ∧ (changes (a, s)).φ (rad q) = transition E a s c (rad q) := by
  have hit : rad (p, Radial.zero) ∈ (transition E a s c).source := by
    rw [rad_zero]
    exact source E a s c p.property
  have near : ∀ᶠ x in 𝓝 (rad (p, Radial.zero)),
      x ∈ (transition E a s c).source ∧ (changes (a, s)).φ x = transition E a s c x :=
    Filter.Eventually.and ((transition E a s c).open_source.mem_nhds hit)
      (by rw [rad_zero]; exact extend p)
  exact (contMDiff_rad.continuous.continuousAt (x := (p, Radial.zero))).eventually near

theorem seam (extend : Extends (changes (a, s)) (transition E a s c)) :
    SmoothSeam (replace E changes) a s Radial.unit := by
  intro p
  have hit : rad (p, Radial.zero) ∈ c.K.source := by
    rw [rad_zero]
    exact c.rimK p.property
  have smoothK := c.K.contMDiffOn_toFun.contMDiffAt (c.K.open_source.mem_nhds hit)
  apply (smoothK.comp _ (contMDiff_rad _)).congr_of_eventuallyEq
  filter_upwards [on_ball E changes a s c extend p] with q he
  obtain ⟨⟨hk, hb⟩, eq⟩ := he
  change paste (replace E changes) a s Radial.unit q = c.K (rad q)
  rcases le_total 0 q.2.val with h | h
  · exact (Germ.at_core (replace E changes) a s Radial.unit q h).trans (c.core q hk h).symm
  refine (Germ.at_cap (replace E changes) a s Radial.unit q h).trans ?_
  let x := restrict (changes (a, s)) (ray (shellPoint q))
  have val : x.val = c.B.symm (c.K (rad q)) := by
    change (changes (a, s)).φ (ray (shellPoint q)).val = _
    rw [← rad_cap _ h]
    exact eq
  have hx : x.val ∈ c.B.source := by
    rw [val]
    exact c.B.toPartialEquiv.map_target hb
  change E.capping.cap (a, s) x = _
  rw [← c.cap x hx, val]
  exact c.B.toPartialEquiv.right_inv hb

theorem corrected (extend : Extension)
    (charts : ∀ a : E.tubes.Index, ∀ s : Bool, Nonempty (Charts E a s)) :
    ∃ choices : E.tubes.Boundary → Change, ∀ b : E.tubes.Boundary,
      SmoothSeam (replace E choices) b.1 b.2 Radial.unit := by
  let C (b : E.tubes.Boundary) := (charts b.1 b.2).some
  have available (b : E.tubes.Boundary) : ∃ d : Change, Extends d (transition E b.1 b.2 (C b)) :=
    extend _ (source E _ _ _) (pointwise E _ _ _) (preserves_side E _ _ _)
  choose d hd using available
  exact ⟨d, fun b => seam E d b.1 b.2 (C b) (hd b)⟩

end Poincare.Reparametrize
