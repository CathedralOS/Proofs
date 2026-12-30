import Closed

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E)

-- Exclude the discarded vertices in both patches. In the source
-- remove the blocks of inactive edges, in the capped space those of active edges.
noncomputable def outside (D : Edges E) := (plate E x.1 x.2ᶜ ∪ blocks E D)ᶜ

theorem open_outside (D : Edges E) : IsOpen (outside E x D) :=
  ((plate_compact E _ _).union (compact E D)).isClosed.isOpen_compl

theorem apart (hx : Good E x) : Disjoint (stage E x) (plate E x.1 x.2ᶜ) := by
  apply Set.disjoint_left.mpr
  rintro p (inside | tube) hout
  · obtain ⟨y, ⟨hy, _⟩, rfl⟩ := inside
    obtain ⟨v, ⟨hv, _⟩, eq⟩ := hout
    obtain rfl := (dst_emb E).injective eq
    exact hv hy
  · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp tube
    obtain ⟨s, _, gone⟩ := (strip_plate E _ _ _ _).mp hout
    exact gone (hx.ends b.val b.property s)

theorem covers (hx : Good E x) :
    stage E x ⊆ outside E x x.1ᶜ ∪ outside E x x.1 := by
  intro p hp
  have away := Set.disjoint_left.mp (apart E x hx) hp
  by_cases h : p ∈ blocks E x.1
  · exact Or.inl (fun hm => hm.elim away (Set.disjoint_left.mp (disjoint_blocks E x.1) h))
  exact Or.inr (fun hm => hm.elim away h)

theorem left_mem (p : M.Carrier) (h : src E p ∈ outside E x x.1ᶜ) :
    src E p ∈ stage E x := by
  rcases OneTube.cover E p with ⟨z, rfl⟩ | ⟨b, z, rfl⟩
  · rw [common] at h ⊢
    refine Or.inl (plate_core E _ _ z ?_)
    by_contra gone
    exact h (Or.inl (plate_core E _ _ z gone))
  · have keep : b ∈ x.1 := by
      by_contra gone
      exact h (Or.inr (strip_mem E (D := x.1ᶜ) gone z))
    exact Or.inr (mem_iUnion.mpr ⟨⟨b, keep⟩, z, rfl⟩)

theorem right_mem (p : E.capped.Carrier) (h : dst E p ∈ outside E x x.1) :
    dst E p ∈ stage E x := by
  have keep : p ∈ stays E x.1 := by
    have full : p ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) :=
      E.capping.exhaustive.symm ▸ mem_univ p
    rcases full with core | caps
    · exact Or.inl core
    obtain ⟨⟨a, s⟩, z, rfl⟩ := mem_iUnion.mp caps
    have inactive : a ∉ x.1 := fun ha => h (Or.inr (ball_mem E ha s z))
    exact Or.inr (mem_iUnion.mpr ⟨⟨a, inactive⟩, mem_iUnion.mpr ⟨s, mem_range_self z⟩⟩)
  refine Or.inl ⟨p, ⟨?_, keep⟩, rfl⟩
  by_contra gone
  exact h (Or.inl ⟨p, ⟨gone, keep⟩, rfl⟩)

theorem left_range : stage E x ∩ outside E x x.1ᶜ ⊆ range (src E) := by
  rintro _ ⟨(⟨p, ⟨_, keep⟩, rfl⟩ | tube), h⟩
  · rcases keep with ⟨z, rfl⟩ | caps
    · exact ⟨z.val, common E z⟩
    obtain ⟨b, hb⟩ := mem_iUnion.mp caps
    obtain ⟨s, z, rfl⟩ := mem_iUnion.mp hb
    exact (h (Or.inr (ball_mem E (D := x.1ᶜ) b.property s z))).elim
  · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp tube
    exact ⟨band E b.val z, rfl⟩

theorem right_range : stage E x ∩ outside E x x.1 ⊆ range (dst E) := by
  rintro _ ⟨(⟨p, _, rfl⟩ | tube), h⟩
  · exact mem_range_self _
  obtain ⟨b, z, rfl⟩ := mem_iUnion.mp tube
  exact (h (Or.inr (strip_mem E b.property z))).elim

end Poincare.Patches
