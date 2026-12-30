import Fit
import Piece

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed) (x y : State E)
    (hx : Good E x) (hy : Good E y)

theorem join_port {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]
    (H : X ≃ₜ stage E x) (A : Set (Ambient E))
    (active : a ∈ x.1) (gone : a ∉ y.1) (join : FitsAtSpeed E a s v) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ∀ (c : BallChart 3 (𝓡 3) (stage E y)), Marked E a s y A c →
    ∀ (i : c.Punctured → X), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ c.interiorToPunctured) →
    ∀ (f : Revised E a s v A c), (∀ p, (H (i p)).val = f.map p) →
    ∀ q, (H q).val ∈ range (port E a s) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H q := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  have := Patches.smooth E y hy
  intro _ _ c m i hi f realize q hit
  obtain ⟨w, hw⟩ := hit
  obtain ⟨p, hp, base⟩ := outer_point E a s m w
  let j := i ∘ c.interiorToPunctured
  let g := H ∘ j
  have image : (g p).val = port E a s w :=
    (realize _).trans ((f.base _ base).trans hp)
  have left : p.val.val ∈ Patches.outside E y y.1 := by
    rintro (out | bad)
    · exact Set.disjoint_left.mp (Patches.apart E y hy) p.val.property out
    rw [hp, ← at_end E a s w] at bad
    exact Set.disjoint_left.mp (disjoint_blocks E y.1) bad
      (strip_mem E (D := y.1ᶜ) gone _)
  have right : (g p).val ∈ Patches.outside E x x.1ᶜ := by
    rintro (out | bad)
    · exact Set.disjoint_left.mp (Patches.apart E x hx) (g p).property out
    rw [image, ← at_end E a s w] at bad
    exact Set.disjoint_left.mp (disjoint_blocks E x.1) (strip_mem E active _) bad
  obtain ⟨l, hl, fl⟩ := Poincare.Embedding.capped E y hy p.val left
  obtain ⟨r, hr, fr⟩ := Poincare.Embedding.original E x hx (g p) right
  have center : l p.val = E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) w) :=
    (dst_emb E).injective ((fl _ hl).trans hp)
  have e : j p = q := H.injective (Subtype.ext (image.trans hw))
  rw [← e]
  obtain ⟨k, hk, fit⟩ := join w
  refine cancel (g := H) p (hi p) (agree (g := g) p (inclusion c.interior p)
    (H.continuous.comp hi.contMDiff.continuous) l r k hl hr (center.symm ▸ hk) ?_)
  intro u lu ru ku
  apply fit _ ku
  have fml : src E (r (g u)) = f.map (c.interiorToPunctured u) :=
    (fr _ ru).trans (realize _)
  have val : dst E (l u.val) = u.val.val := fl _ lu
  have mem := (Set.ext_iff.mp m.punctured u.val.val).mp ⟨c.interiorToPunctured u, rfl⟩
  rcases mem with b | ⟨z, hz⟩
  · have pair : src E (r (g u)) = dst E (l u.val) :=
      fml.trans ((f.base _ b).trans val.symm)
    obtain ⟨b, old, new⟩ := (Prune.mixed E _ _).mp pair
    exact Or.inl ⟨b, new.symm, old.symm⟩
  exact Or.inr ⟨z, (dst_emb E).injective (val.trans hz.symm),
    (src_emb E).injective (fml.trans (f.radial _ z hz.symm))⟩

end Poincare.Radial
