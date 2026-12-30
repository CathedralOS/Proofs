import Support
import Annulus

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed) (x y : State E)
    (hx : Good E x) (hy : Good E y)

theorem in_ring {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]
    (H G : X ≃ₜ stage E x) (A : Set (Ambient E))
    (mem : a ∈ x.1) (gone : a ∉ y.1) (keep : vertex E a s ∈ y.2) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ∀ (c : BallChart 3 (𝓡 3) (stage E y)), Marked E a s y A c →
    ∀ (i : c.Punctured → X), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ c.interiorToPunctured) →
    ∀ (f : Cylinder.Piece E a s A c), (∀ p, (H (i p)).val = f.map p) →
    ∀ (g : Revised E a s v A c), (∀ p, (G (i p)).val = g.map p) →
    ∀ q, (H q).val ∈ region E a s → (G q).val ∉ range (port E a s) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G q := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  have := Patches.smooth E y hy
  intro _ _ c m i hi f old g new q hit miss
  obtain ⟨z, hz, eq⟩ := hit
  obtain ⟨u, hu⟩ := (Set.ext_iff.mp m.punctured _).mpr (Or.inr (mem_range_self z))
  change u.val.val = annulus E a s z at hu
  have qeq : i u = q := H.injective (Subtype.ext ((old _).trans ((f.radial _ _ hu).trans eq)))
  subst q
  have lo : z.2 ≠ Interiors.inner := by
    intro e
    change 1 / 2 ≤ z.2.val at hz
    rw [e] at hz
    norm_num [Interiors.inner] at hz
  have high : z.2 ≠ Interiors.outer := by
    intro he
    apply miss
    rw [new, g.radial u z hu]
    have same : z = (z.1, Interiors.outer) := Prod.ext rfl he
    rw [same, rim, at_outer, m.outer_eq]
    exact mem_range_self _
  obtain ⟨p, rfl⟩ := Flanks.covers z lo high
  obtain ⟨k, hk, eval⟩ := annular E a s y hy gone keep
  refine route E hi (H := G) k hk (fun r => enter_ring E a s m _ r (eval r))
    ?_ u p (Subtype.ext (hu.trans (eval p).symm))
  intro j hj
  exact through v E a s x hx mem _ (fun r => (new _).trans
    (g.radial _ _ ((congrArg Subtype.val (hj r)).trans (eval r))))

end Poincare.Radial
