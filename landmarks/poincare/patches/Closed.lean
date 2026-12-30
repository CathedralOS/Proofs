import Prune

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- In the ambient space group each closed strip with its two closed caps.
noncomputable def block (a : E.tubes.Index) : Set (Ambient E) :=
  range (strip E a) ∪ ⋃ s, range (ball E a s)

noncomputable def blocks (D : Edges E) := ⋃ a : D, block E a.val

theorem compact (D : Edges E) : IsCompact (blocks E D) :=
  isCompact_iUnion fun a : D => (isCompact_range (strip E a.val).continuous).union
    (isCompact_iUnion fun s => isCompact_range (ball E a.val s).continuous)

theorem strip_cap {a b : E.tubes.Index} (s : Bool) (ne : a ≠ b) :
    Disjoint (range (strip E a)) (range (ball E b s)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨w, eq⟩
  obtain ⟨p, hp, hc⟩ := (Prune.mixed E (band E a z) (E.capping.cap (b, s) w)).mp eq.symm
  have hit : E.capping.cap (b, s) w ∈
      range E.capping.coreInclusion ∩ range (E.capping.cap (b, s)) :=
    ⟨⟨p, hc⟩, mem_range_self _⟩
  rw [E.capping.core_cap_intersection] at hit
  obtain ⟨q, hq⟩ := hit
  exact Set.disjoint_left.mp (disjoint_strips E ne) (mem_range_self z)
    ⟨_, (at_end E b s q).trans ((congrArg (dst E) hq).trans eq)⟩

theorem disjoint_blocks (D : Edges E) : Disjoint (blocks E D) (blocks E Dᶜ) := by
  apply Set.disjoint_left.mpr
  intro p ha hb
  obtain ⟨a, h⟩ := mem_iUnion.mp ha
  obtain ⟨b, k⟩ := mem_iUnion.mp hb
  have ne : a.val ≠ b.val := fun eq => b.property (eq ▸ a.property)
  rcases h with stripA | capsA <;> rcases k with stripB | capsB
  · exact Set.disjoint_left.mp (disjoint_strips E ne) stripA stripB
  · obtain ⟨s, hs⟩ := mem_iUnion.mp capsB
    exact Set.disjoint_left.mp (strip_cap E s ne) stripA hs
  · obtain ⟨s, hs⟩ := mem_iUnion.mp capsA
    exact Set.disjoint_left.mp (strip_cap E s ne.symm) stripB hs
  · obtain ⟨s, w, rfl⟩ := mem_iUnion.mp capsA
    obtain ⟨t, z, eq⟩ := mem_iUnion.mp capsB
    have diff : (a.val, s) ≠ (b.val, t) := fun h => ne (congrArg Prod.fst h)
    exact Set.disjoint_left.mp (E.capping.cap_disjoint diff)
      (mem_range_self w) ⟨z, (dst_emb E).injective eq⟩

theorem strip_mem {D : Edges E} {a : E.tubes.Index} (ha : a ∈ D) (z : Band) :
    strip E a z ∈ blocks E D := mem_iUnion.mpr ⟨⟨a, ha⟩, Or.inl (mem_range_self z)⟩

theorem ball_mem {D : Edges E} {a : E.tubes.Index} (ha : a ∈ D) (t : Bool) (z : Recap.Ball) :
    ball E a t z ∈ blocks E D :=
  mem_iUnion.mpr ⟨⟨a, ha⟩, Or.inr (mem_iUnion.mpr ⟨t, mem_range_self z⟩)⟩

end Poincare.Patches
