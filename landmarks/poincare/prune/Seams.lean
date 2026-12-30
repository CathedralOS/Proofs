import Replace

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem strip_plate (D : Edges E) (V : Nodes E) (b : E.tubes.Index) (z : Band) :
    strip E b z ∈ plate E D V ↔ ∃ t, z = rim t z.val.1 ∧ vertex E b t ∈ V := by
  constructor
  · rintro ⟨y, ⟨hv, _⟩, eq⟩
    obtain ⟨p, hp, rfl⟩ := (mixed E (band E b z) y).mp eq.symm
    obtain ⟨t, ht⟩ := seam E (a := b) (z := z) (hp ▸ p.property)
    have same : p = E.tubes.coreBoundarySphere (b, t) z.val.1 :=
      Subtype.ext (hp.trans (congrArg (band E b) ht))
    rw [mem_preimage, same, boundary_vertex] at hv
    exact ⟨t, ht, hv⟩
  · rintro ⟨t, ht, hv⟩
    rw [ht, at_end]
    apply plate_core
    rwa [boundary_vertex]

theorem strip_meets (D : Edges E) (V : Nodes E) (b : E.tubes.Index) (t : Bool)
    (yes : vertex E b t ∈ V) (no : vertex E b (!t) ∉ V) :
    range (strip E b) ∩ plate E D V = range (port E b t) := by
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    obtain ⟨r, hr, hv⟩ := (strip_plate E D V b z).mp h
    have same : r = t := by
      by_contra ne
      have opp : r = !t := by revert ne; cases r <;> cases t <;> simp
      exact no (opp ▸ hv)
    exact ⟨z.val.1, (at_end E b t z.val.1).symm.trans (congrArg _ (same ▸ hr.symm))⟩
  · rintro ⟨p, rfl⟩
    exact ⟨⟨_, at_end E b t p⟩, plate_core E D V _ (by rw [boundary_vertex]; exact yes)⟩

theorem separate_band (D : Edges E) (b : E.tubes.Index) (absent : b ∉ D) :
    Disjoint (range (strip E b)) (bands E D) := by
  apply Set.disjoint_left.mpr
  intro p hp h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (disjoint_strips E (show b ≠ i.val from fun eq => absent (eq.symm ▸ i.property))) hp hi

variable (x : State E) (e : End E)

theorem separate (leaf : Active E x e) : Disjoint (tip E x e) (rest E x e) := by
  apply Set.disjoint_left.mpr
  rintro p hp (plate_mem | bands_mem)
  · obtain ⟨u, ⟨hu, _⟩, rfl⟩ := hp
    obtain ⟨v, ⟨hv, _⟩, eq⟩ := plate_mem
    obtain rfl := (dst_emb E).injective eq
    exact hv.2 hu
  · obtain ⟨b, z, rfl⟩ := mem_iUnion.mp bands_mem
    obtain ⟨t, _, hv⟩ := (strip_plate E x.1 {node E e} b.val z).mp hp
    exact b.property.2 (congrArg Prod.fst (leaf.unique b.val b.property.1 t hv))

theorem near_seam (hx : Good E x) (leaf : Active E x e) :
    range (strip E e.1) ∩ tip E x e = range (port E e.1 e.2) :=
  strip_meets E x.1 {node E e} _ _ rfl (far E x e hx leaf).2

theorem far_seam (hx : Good E x) (leaf : Active E x e) :
    range (strip E e.1) ∩ rest E x e = range (port E e.1 (!e.2)) := by
  have gone : e.1 ∉ (drop E x e).1 := fun h => h.2 rfl
  rw [rest, inter_union_distrib_left, (separate_band E _ _ gone).inter_eq, union_empty]
  apply strip_meets E _ _ _ _ (far E x e hx leaf)
  rw [Bool.not_not]
  exact fun h => h.2 rfl

theorem cap_seam (hx : Good E x) (leaf : Active E x e) :
    range (ball E e.1 (!e.2)) ∩ rest E x e = range (port E e.1 (!e.2)) := by
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    let b := (e.1, !e.2)
    have core : E.capping.cap b z ∈ range E.capping.coreInclusion := by
      rcases h with ⟨p, ⟨_, keep⟩, eq⟩ | bands_mem
      · have same : p = E.capping.cap b z := (dst_emb E).injective eq
        subst p
        exact core_stays E x.1 keep leaf.mem (!e.2) (mem_range_self z)
      obtain ⟨i, w, eq⟩ := mem_iUnion.mp bands_mem
      obtain ⟨p, _, hp⟩ := (mixed E (band E i.val w) (E.capping.cap b z)).mp eq
      exact ⟨p, hp⟩
    have hit : E.capping.cap b z ∈ range E.capping.coreInclusion ∩ range (E.capping.cap b) :=
      ⟨core, mem_range_self z⟩
    rw [E.capping.core_cap_intersection] at hit
    obtain ⟨p, hp⟩ := hit
    exact ⟨p, congrArg (dst E) hp⟩
  · rintro ⟨p, rfl⟩
    refine ⟨⟨sphereToClosedCell ((E.capping.attaching (e.1, !e.2)).symm p),
      congrArg (dst E) (attached_eq E e.1 (!e.2) p)⟩, Or.inl ?_⟩
    apply plate_core
    rw [boundary_vertex]
    exact far E x e hx leaf

end Poincare.Prune
