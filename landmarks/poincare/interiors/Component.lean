import Near

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- If one patch type covers the whole stage and its image is an open
-- component, the identification with that component is smooth both ways.
theorem component (x : State E) (hx : Good E x) {P : Stage.{u}}
    (i : C(P.Carrier, Ambient E)) (hi : Topology.IsEmbedding i)
    (K : ConnectedComponents P.Carrier)
    (image : stage E x = i '' P.componentSet K)
    (cover : let _ := Patches.atlas E x hx
      ∀ p : stage E x, ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) P.Carrier ∞,
        p ∈ d.source ∧ Fits E x i d.toOpenPartialHomeomorph) :
    let _ := Patches.atlas E x hx
    ∃ f : (P.component K).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E x, ∀ p, (f p).val = i p.val := by
  let _ := Patches.atlas E x hx
  let U := P.componentOpen K
  have mem (p : U) : i p.val ∈ stage E x := by rw [image]; exact ⟨_, p.property, rfl⟩
  let g : U → stage E x := fun p => ⟨i p.val, mem p⟩
  have bij : Function.Bijective g := by
    refine ⟨fun _ _ h => Subtype.ext (hi.injective (congrArg Subtype.val h)), ?_⟩
    intro p
    have hp := (Set.ext_iff.mp image p.val).mp p.property
    obtain ⟨q, hq, eq⟩ := hp
    exact ⟨⟨q, hq⟩, Subtype.ext eq⟩
  let f := Equiv.ofBijective g bij
  have cf : Continuous f := (i.continuous.comp continuous_subtype_val).subtype_mk mem
  have forward : ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
    intro p
    obtain ⟨d, hp, fit⟩ := cover (f p)
    have eq (w : U) (hw : f w ∈ d.source) : d (f w) = w.val := hi.injective (fit _ hw)
    have target : p.val ∈ d.target := (eq p hp) ▸ d.toPartialEquiv.map_source hp
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d.symm p.val :=
      d.symm.contMDiffOn_toFun.contMDiffAt (d.open_target.mem_nhds target)
    apply (hd.comp p (contMDiff_subtype_val (U := U)).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [cf.continuousAt (d.open_source.mem_nhds hp)] with w hw
    change f w = d.symm w.val
    exact (d.toPartialEquiv.left_inv hw).symm.trans (congrArg d.symm (eq w hw))
  have backward : ContMDiff (𝓡 3) (𝓡 3) ∞ f.symm := by
    apply (ContMDiff.subtypeVal_comp_iff U f.symm).mp
    intro p
    obtain ⟨d, hp, fit⟩ := cover p
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d p :=
      d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hp)
    apply hd.congr_of_eventuallyEq
    filter_upwards [d.open_source.mem_nhds hp] with w hw
    exact hi.injective ((congrArg Subtype.val (f.apply_symm_apply w)).trans (fit _ hw).symm)
  exact ⟨⟨f, forward, backward⟩, fun _ => rfl⟩

theorem terminal (k : ConnectedComponents E.capped.Carrier) :
    let _ := Patches.atlas E (single E k) (singleton_good E k)
    ∃ f : (E.capped.component k).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E (single E k),
      ∀ p, (f p).val = dst E p.val := by
  have h := singleton_good E k
  refine component E _ h (P := E.capped) _ (dst_emb E) k (Prune.last E k) ?_
  intro _ p
  apply capped E _ h p
  rintro (out | hit)
  · exact Set.disjoint_left.mp (apart E _ h) p.property out
  obtain ⟨b, _⟩ := mem_iUnion.mp hit
  exact b.property.elim

end Poincare.Interiors
