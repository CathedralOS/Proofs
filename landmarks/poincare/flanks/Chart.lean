import Cylinder

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace Model T] [ChartedSpace Model X] [ChartedSpace Model Y]

-- Verify a map in a source parametrization with the Euclidean model.
theorem cancel {f : T → X} {g : X → Y} (p : T)
    (hf : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f p)
    (hg : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (g ∘ f) p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f p) := by
  obtain ⟨k, hk, h⟩ := hf
  obtain ⟨l, hl, j⟩ := hg
  refine ⟨k.symm.trans l, ?_, ?_⟩
  · rw [h hk]
    exact ⟨k.toPartialEquiv.map_source hk,
      show k.symm (k p) ∈ l.source from (k.toPartialEquiv.left_inv hk).symm ▸ hl⟩
  intro q hq
  have eq : f (k.symm q) = q :=
    (h (k.toPartialEquiv.map_target hq.1)).trans (k.toPartialEquiv.right_inv hq.1)
  exact (congrArg g eq).symm.trans (j hq.2)

theorem inclusion [IsManifold (𝓡 3) ∞ X] (V : TopologicalSpace.Opens X) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Subtype.val : V → X) :=
  Manifold.isLocalDiffeomorph_of_injective_mfderiv _ contMDiff_subtype_val
    ((Manifold.IsImmersion.of_opens (I := (𝓡 3)) (n := ∞) V).mfderiv_injective (by simp)) rfl

theorem restrict [IsManifold (𝓡 3) ∞ X] (V : TopologicalSpace.Opens X)
    (f : T → V) (hf : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (fun p => (f p).val)) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := by
  intro p
  obtain ⟨k, hk, h⟩ := inclusion V (f p)
  obtain ⟨l, hl, j⟩ := hf p
  refine ⟨l.trans k.symm, ⟨hl, ?_⟩, ?_⟩
  · change l p ∈ k.target
    rw [(j hl).symm.trans (h hk)]
    exact k.toPartialEquiv.map_source hk
  intro q hq
  have r : k.symm (l q) ∈ k.source := k.toPartialEquiv.map_target hq.2
  exact Subtype.ext ((j hq.1).trans ((k.toPartialEquiv.right_inv hq.2).symm.trans (h r).symm))

theorem diffeo (h : X ≃ₜ Y) (reg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ h) :
    ∃ d : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y, ∀ p, d p = h p := by
  refine ⟨⟨h.toEquiv, reg.contMDiff, ?_⟩, fun _ => rfl⟩
  have comp : h.symm ∘ h = id := funext h.symm_apply_apply
  intro q
  obtain ⟨p, rfl⟩ := h.surjective q
  exact (cancel (g := h.symm) p (reg p) (by
    rw [comp]
    exact (Diffeomorph.refl (𝓡 3) X ∞).isLocalDiffeomorph p)).contMDiffAt

end Poincare.Flanks
