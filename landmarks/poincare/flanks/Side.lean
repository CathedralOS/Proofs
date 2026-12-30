import Route

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (x y : State E) (hx : Good E x) (hy : Good E y)

-- Use the same argument on both sides of the quotient. A point of
-- the punctured summand is on the open base, on the new inner sphere,
-- strictly inside the annulus, or on the old port.
theorem flank {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]
    (H : X → stage E x) (A : Set (Ambient E)) (U : TopologicalSpace.Opens (stage E x))
    (mem : a ∈ x.1) (gone : a ∉ y.1) (keep : vertex E a s ∈ y.2)
    (space : stage E y = A ∪ range (ball E a s))
    (meet : range (ball E a s) ∩ A = range (port E a s)) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ∀ (h : U ≃ₘ⟮𝓡 3, 𝓡 3⟯ uncap E y a s), (∀ p, (h p).val.val = p.val.val) →
    ∀ (c : BallChart 3 (𝓡 3) (stage E y)), Marked E a s y A c →
    ∀ (i : c.Punctured → X), IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (i ∘ c.interiorToPunctured) →
    ∀ (f : Cylinder.Piece E a s A c), (∀ p, (H (i p)).val = f.map p) →
    (∀ z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (i (c.boundaryMap z))) →
    ∀ u, (H (i u)).val ∉ range (port E a s) → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (i u) := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  have := Patches.smooth E x hx
  have := Patches.smooth E y hy
  intro _ _ h eq c m i hi f realize seam u miss
  have hit := (Set.ext_iff.mp m.punctured u.val.val).mp ⟨u, rfl⟩
  rcases hit with base | ⟨z, hz⟩
  · have out : u.val.val ∉ range (ball E a s) := by
      intro bad
      rw [realize, f.fixed _ base] at miss
      exact miss ((Set.ext_iff.mp meet _).mp ⟨bad, base⟩)
    let p : uncap E y a s := ⟨u.val, out⟩
    refine route E hi (H := H) Subtype.val (inclusion (uncap E y a s))
      (enter_open E a s m space) ?_ u p rfl
    intro k hk
    have formula : H ∘ i ∘ k = Subtype.val ∘ h.symm := by
      funext q
      have inA := ((Set.ext_iff.mp space _).mp q.val.property).resolve_right
        (show q.val.val ∉ range (ball E a s) from q.property)
      apply Subtype.ext
      change (H (i (k q))).val = (h.symm q).val.val
      rw [realize, f.fixed _ (by rw [hk q]; exact inA), hk q]
      exact (congrArg (fun r : uncap E y a s => r.val.val) (h.apply_symm_apply q)).symm.trans
        (eq (h.symm q))
    rw [formula]
    intro q
    exact (h.symm.isLocalDiffeomorph q).comp (𝓡 3) _ (inclusion U _)
  by_cases lo : z.2 = Interiors.inner
  · have e : u = c.boundaryMap z.1 := by
      refine Subtype.ext (Subtype.ext (hz.symm.trans ?_))
      rw [m.inner_eq]
      exact congrArg _ (Prod.ext rfl lo)
    rw [e]
    exact seam _
  have high : z.2 ≠ Interiors.outer := by
    intro he
    apply miss
    rw [realize, f.radial u z hz.symm]
    have same : z = (z.1, Interiors.outer) := Prod.ext rfl he
    rw [same, at_outer, m.outer_eq]
    exact mem_range_self _
  obtain ⟨p, rfl⟩ := covers z lo high
  obtain ⟨g, hg, eval⟩ := annular E a s y hy gone keep
  refine route E hi (H := H) g hg (fun q => enter_ring E a s m _ q (eval q))
    ?_ u p (Subtype.ext (hz.symm.trans (eval p).symm))
  intro k hk
  exact regular E a s x hx mem _ (fun q => (realize _).trans
    (f.radial (k q) (polar q) ((congrArg Subtype.val (hk q)).trans (eval q))))

end Poincare.Flanks
