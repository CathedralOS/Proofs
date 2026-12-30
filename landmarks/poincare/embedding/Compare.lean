import Coordinates

namespace Poincare.Embedding
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Set
open scoped Manifold ContDiff Topology
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (x : State E)

variable (y : State E)

def Aligned (p : Ambient E) : Prop :=
  (p ∈ outside E x x.1ᶜ ∧ p ∈ outside E y y.1ᶜ) ∨
  (p ∈ outside E x x.1 ∧ p ∈ outside E y y.1)

theorem shared (hx : Good E x) (hy : Good E y)
    (U : TopologicalSpace.Opens (stage E x)) (V : TopologicalSpace.Opens (stage E y))
    (f : U → V) (same : ∀ p, (f p).val.val = p.val.val)
    (both : ∀ p : U, Aligned E x y p.val.val) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E y hy
    ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E y hy
  have := Patches.smooth E x hx
  have := Patches.smooth E y hy
  let g : U → stage E y := Subtype.val ∘ f
  have cg : Continuous g := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    rw [show Subtype.val ∘ g = fun p : U => p.val.val from funext same]
    exact continuous_subtype_val.comp continuous_subtype_val
  apply (ContMDiff.subtypeVal_comp_iff V f).mp
  intro p
  suffices pair : ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) (stage E y) ∞,
      p.val ∈ d.source ∧ g =ᶠ[𝓝 p] d ∘ Subtype.val by
    obtain ⟨d, hp, loc⟩ := pair
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d p.val :=
      d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hp)
    exact (hd.comp p (contMDiff_subtype_val (U := U)).contMDiffAt).congr_of_eventuallyEq loc
  have through {P : Stage.{u}} (i : C(P.Carrier, Ambient E)) (inj : Function.Injective i)
      (k : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) P.Carrier ∞)
      (l : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E y) P.Carrier ∞)
      (hk : p.val ∈ k.source) (hk' : Fits E x i k.toOpenPartialHomeomorph)
      (hl : g p ∈ l.source) (hl' : Fits E y i l.toOpenPartialHomeomorph) :
      p.val ∈ (k.trans l.symm).source ∧ g =ᶠ[𝓝 p] (k.trans l.symm) ∘ Subtype.val := by
    have eq (w : U) (h : w.val ∈ k.source) (j : g w ∈ l.source) : k w.val = l (g w) :=
      inj ((hk' _ h).trans ((same w).symm.trans (hl' _ j).symm))
    refine ⟨⟨hk, show k p.val ∈ l.target by rw [eq p hk hl]; exact l.toPartialEquiv.map_source hl⟩, ?_⟩
    filter_upwards [(k.open_source.preimage continuous_subtype_val).mem_nhds (show p ∈
      (Subtype.val : U → stage E x) ⁻¹' k.source from hk), cg.continuousAt (l.open_source.mem_nhds hl)]
      with w h j
    change g w = l.symm (k w.val)
    rw [eq w h j]
    exact (l.toPartialEquiv.left_inv j).symm
  rcases both p with ⟨a, b⟩ | ⟨a, b⟩
  · obtain ⟨k, hk, fit⟩ := original E x hx p.val a
    obtain ⟨l, hl, fit'⟩ := original E y hy (g p) (by change (f p).val.val ∈ _; rwa [same])
    exact ⟨_, through _ (src_emb E).injective k l hk fit hl fit'⟩
  · obtain ⟨k, hk, fit⟩ := capped E x hx p.val a
    obtain ⟨l, hl, fit'⟩ := capped E y hy (g p) (by change (f p).val.val ∈ _; rwa [same])
    exact ⟨_, through _ (dst_emb E).injective k l hk fit hl fit'⟩

end Poincare.Embedding
