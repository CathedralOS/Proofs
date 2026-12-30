import Prune

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Set

-- Local path connectivity lets the open-cover calculation be used again
-- after the next cut. Both properties descend along a retraction.
structure Simple (X : Type*) [TopologicalSpace X] : Prop where
  localPaths : LocallyPathConnectedSpace X
  simple : SimplyConnectedSpace X

theorem transport {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (hx : Simple X) : Simple Y := by
  have := hx.localPaths
  exact ⟨e.locallyPathConnectedSpace, e.symm.toHomotopyEquiv.simplyConnectedSpace (hY := hx.simple)⟩

theorem retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (i : C(X, Y)) (r : C(Y, X)) (left : Function.LeftInverse r i)
    (hy : Simple Y) : Simple X := by
  have := hy.localPaths
  have := hy.simple
  have q := Topology.IsQuotientMap.of_inverse i.continuous r.continuous left
  refine ⟨q.locallyPathConnectedSpace, simply_connected_iff_paths_homotopic'.mpr
    ⟨q.surjective.pathConnectedSpace r.continuous, ?_⟩⟩
  intro a b p w
  have post : ∀ f : X → X, ∀ h : Continuous f, f = r ∘ i →
      Path.Homotopic (p.map h) (w.map h) := by
    rintro _ _ rfl
    rw [← Path.map_map _ i.continuous r.continuous, ← Path.map_map _ i.continuous r.continuous]
    exact (SimplyConnectedSpace.paths_homotopic _ _).map r
  simpa only [Path.map_id] using post id continuous_id left.comp_eq_id.symm

-- Work in an ambient Hausdorff space, so that the closed bases and
-- the actual intermediate component all have their subspace topologies.
theorem side {X : Type*} [TopologicalSpace X] (C A B : Set X)
    (h : Simple C) (ha : IsClosed A) (hb : IsClosed B) (apart : Disjoint A B)
    (overlap : IsSimplyConnected (C \ (A ∪ B))) : Simple ↥(C \ A) := by
  have := h.localPaths
  have := h.simple
  refine ⟨?_, Remainder.relative_side C A B (fun _ => inferInstance) ha hb apart overlap⟩
  let U : Set C := Subtype.val ⁻¹' Aᶜ
  have : LocallyPathConnectedSpace U :=
    (ha.isOpen_compl.preimage continuous_subtype_val).locallyPathConnectedSpace
  have eq : C \ A = (Subtype.val : C → X) '' U := by ext; simp [U]
  rw [eq]
  exact (Topology.IsEmbedding.subtypeVal.homeomorphImage U).locallyPathConnectedSpace

end Poincare.Stages
