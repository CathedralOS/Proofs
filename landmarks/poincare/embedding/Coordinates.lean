import Local

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (x : State E)

theorem original (hx : Good E x) (p : stage E x) (hp : p.val ∈ outside E x x.1ᶜ) :
    let _ := Patches.atlas E x hx
    ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) M.Carrier ∞,
      p ∈ d.source ∧ Fits E x (src E) d.toOpenPartialHomeomorph := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  obtain ⟨k, hk, fit⟩ := patch E x _ (src_emb E) _ (open_outside E x _)
    (left_mem E x) (left_range E x) p hp
  obtain ⟨d, hd⟩ := identify k (fun q =>
    IsManifold.subset_maximalAtlas (show k.trans (chartAt Model q) ∈ basic E x from
      Or.inl ⟨k, fit, q, rfl⟩))
  subst k
  exact ⟨d, hk, fit⟩

theorem capped (hx : Good E x) (p : stage E x) (hp : p.val ∈ outside E x x.1) :
    let _ := Patches.atlas E x hx
    ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) E.capped.Carrier ∞,
      p ∈ d.source ∧ Fits E x (dst E) d.toOpenPartialHomeomorph := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  obtain ⟨k, hk, fit⟩ := patch E x _ (dst_emb E) _ (open_outside E x _)
    (right_mem E x) (right_range E x) p hp
  obtain ⟨d, hd⟩ := identify k (fun q =>
    IsManifold.subset_maximalAtlas (show k.trans (chartAt Model q) ∈ basic E x from
      Or.inr ⟨k, fit, q, rfl⟩))
  subst k
  exact ⟨d, hk, fit⟩

end Poincare.Embedding
