import Band

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

theorem local_tube :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (E.tubes.tube a ∘ tubePoint E a s) := by
  apply Manifold.isLocalDiffeomorph_of_injective_mfderiv _
    ((E.tubes.smooth a).contMDiff.comp (smooth_point E a s)) _ rfl
  intro p
  rw [mfderiv_comp p ((E.tubes.smooth a).contMDiff.mdifferentiable (by simp) _)
    ((smooth_point E a s).mdifferentiable (by simp) _)]
  exact ((E.tubes.smooth a).isImmersion.mfderiv_injective (by simp) _).comp
    (regular_point E a s p)

theorem regular (x : State E) (hx : Good E x) (active : a ∈ x.1)
    (f : ringDomain → stage E x) (formula : ∀ p, (f p).val = side E a s (polar p)) :
    let _ := Patches.atlas E x hx
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
  let _ := Patches.atlas E x hx
  intro _ p
  have inside : (f p).val ∈ Patches.outside E x x.1ᶜ := by
    rintro (out | bad)
    · exact Set.disjoint_left.mp (Patches.apart E x hx) (f p).property out
    rw [formula p] at bad
    exact Set.disjoint_left.mp (disjoint_blocks E x.1)
      (strip_mem E active (half E a s (polar p))) bad
  obtain ⟨d, hd, fit⟩ := Poincare.Embedding.original E x hx (f p) inside
  obtain ⟨k, hk, chart⟩ := local_tube E a s p
  have val (q) (hq : q ∈ k.source) : (f q).val = src E (k q) :=
    (formula q).trans (congrArg (src E) (chart hq))
  have eq : d (f p) = k p := (src_emb E).injective ((fit _ hd).trans (val p hk))
  refine ⟨k.trans d.symm, ⟨hk, show k p ∈ d.target from eq ▸ d.toPartialEquiv.map_source hd⟩, ?_⟩
  intro q hq
  have hit : d.symm (k q) ∈ d.source := d.toPartialEquiv.map_target hq.2
  refine Subtype.ext ((val q hq.1).trans ?_)
  exact (congrArg (src E) (d.toPartialEquiv.right_inv hq.2).symm).trans (fit _ hit)

end Poincare.Flanks
