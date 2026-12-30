import Match
import Port
import Converse

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (x y : State E) (hx : Good E x) (hy : Good E y)

theorem attach {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]
    (H : X ≃ₜ stage E x) (A : Set (Ambient E))
    (active : a ∈ x.1) (gone : a ∉ y.1) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ∀ (c : BallChart 3 (𝓡 3) (stage E y)), Marked E a s y A c →
    ∀ (i : c.Punctured → X), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ c.interiorToPunctured) →
    ∀ (f : Cylinder.Piece E a s A c), (∀ p, (H (i p)).val = f.map p) →
    (Compatible E a s ↔
    ∀ v, (H v).val ∈ range (port E a s) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H v) := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  have := Patches.smooth E y hy
  intro _ _ c m i hi f realize
  have both (w : Neck.S2) :
      ∃ v, (H v).val = port E a s w ∧
        (CompatibleAt E a s w ↔ IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H v) := by
    obtain ⟨p, hp, base⟩ := outer_point E a s m w
    let j := i ∘ c.interiorToPunctured
    let g := H ∘ j
    have image : (g p).val = port E a s w :=
      (realize _).trans ((f.fixed _ base).trans hp)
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
    refine ⟨j p, image, ?_, ?_⟩
    · rintro ⟨k, hk, fixed, radial⟩
      refine cancel (g := H) p (hi p) (agree (g := g) p (inclusion c.interior p)
        (H.continuous.comp hi.contMDiff.continuous) l r k hl hr (center.symm ▸ hk) ?_)
      intro q lq rq kq
      have fml : src E (r (g q)) = f.map (c.interiorToPunctured q) :=
        (fr _ rq).trans (realize _)
      have val : dst E (l q.val) = q.val.val := fl _ lq
      have mem := (Set.ext_iff.mp m.punctured q.val.val).mp ⟨c.interiorToPunctured q, rfl⟩
      rcases mem with b | ⟨z, hz⟩
      · have pair : src E (r (g q)) = dst E (l q.val) :=
          fml.trans ((f.fixed _ b).trans val.symm)
        obtain ⟨u, old, new⟩ := (Prune.mixed E _ _).mp pair
        rw [← new]
        exact (fixed u (new.symm ▸ kq)).trans old
      have cap : E.capping.cap (a, s) (ray z) = l q.val :=
        (dst_emb E).injective (hz.trans val.symm)
      rw [← cap, radial z (cap.symm ▸ kq)]
      exact (src_emb E).injective (fml.trans (f.radial _ z hz.symm)).symm
    intro reg
    obtain ⟨k, hk, fixed, radial⟩ := recover_chart E a s m f g
      (fun q => realize _) p ((hi p).comp (𝓡 3) _ reg) l r hl hr fl fr
    exact ⟨k, center ▸ hk, fixed, radial⟩
  constructor
  · rintro join v ⟨w, hw⟩
    obtain ⟨z, hz, ok⟩ := both w
    have e : z = v := H.injective (Subtype.ext (hz.trans hw))
    exact e ▸ ok.mp (join w)
  intro reg w
  obtain ⟨z, hz, ok⟩ := both w
  exact ok.mpr (reg z ⟨w, hz.symm⟩)

end Poincare.Flanks
