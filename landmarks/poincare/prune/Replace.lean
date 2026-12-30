import Tree

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (x : State E) (e : End E)

noncomputable def node := vertex E e.1 e.2
noncomputable def tip := plate E x.1 {node E e}
noncomputable def rest := plate E x.1 (drop E x e).2 ∪ bands E (drop E x e).1
noncomputable def stage := space E x.1 x.2

theorem far (hx : Good E x) (leaf : Active E x e) :
    vertex E e.1 (!e.2) ∈ (drop E x e).2 := by
  refine ⟨hx.ends e.1 leaf.mem _, ?_⟩
  intro eq
  have bad : (!e.2) = e.2 := congrArg Prod.snd (leaf.unique e.1 leaf.mem (!e.2) eq)
  simp at bad

-- A vertex of degree one has exactly one missing open ball, even when
-- it had many incident edges at the start.
theorem punctured (leaf : Active E x e) :
    tip E x e = dst E '' puncture E e.1 e.2 := by
  unfold tip plate
  congr 1
  ext y
  constructor
  · rintro ⟨hy, keep⟩
    refine ⟨hy, ?_⟩
    rintro ⟨z, hz, rfl⟩
    obtain ⟨p, eq⟩ := core_stays E x.1 keep leaf.mem e.2 (mem_range_self z)
    exact outside E p e ⟨z, hz, eq.symm⟩
  · rintro ⟨hy, away⟩
    refine ⟨hy, ?_⟩
    have all : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) := by
      rw [E.capping.exhaustive]
      trivial
    rcases all with core | caps
    · exact Or.inl core
    obtain ⟨⟨b, t⟩, z, rfl⟩ := mem_iUnion.mp caps
    by_cases hb : b ∈ x.1
    · have eq := leaf.unique b hb t ((cap_vertex E (b, t) z).symm.trans hy)
      have norm : ‖z.val‖ = 1 := le_antisymm z.property
        (not_lt.mp fun lt => away ⟨z, lt, congrArg (fun i => E.capping.cap i z) eq.symm⟩)
      let p : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using norm⟩
      exact Or.inl ⟨_, (E.capping.boundary_eq (b, t) p).symm⟩
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, mem_iUnion.mpr ⟨t, z, rfl⟩⟩)

theorem before (hx : Good E x) (leaf : Active E x e) :
    stage E x = tip E x e ∪ rest E x e ∪ range (strip E e.1) := by
  have label : node E e ∈ x.2 := hx.ends _ leaf.mem _
  have parts : plate E x.1 x.2 = tip E x e ∪ plate E x.1 (drop E x e).2 := by
    rw [tip, plate, plate, plate, ← image_union]
    congr 1
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_singleton_iff, drop, mem_sdiff]
    unfold node at label ⊢
    grind
  have tubes : bands E x.1 = bands E (drop E x e).1 ∪ range (strip E e.1) := by
    ext y
    constructor
    · intro h
      obtain ⟨b, hb⟩ := mem_iUnion.mp h
      by_cases eq : b.val = e.1
      · exact Or.inr (eq ▸ hb)
      · exact Or.inl (mem_iUnion.mpr ⟨⟨b.val, b.property, eq⟩, hb⟩)
    · rintro (rem | h)
      · obtain ⟨b, hb⟩ := mem_iUnion.mp rem
        exact mem_iUnion.mpr ⟨⟨b.val, b.property.1⟩, hb⟩
      · exact mem_iUnion.mpr ⟨⟨e.1, leaf.mem⟩, h⟩
  rw [stage, space, parts, tubes, rest]
  ac_rfl

theorem after (hx : Good E x) (leaf : Active E x e) :
    stage E (drop E x e) = rest E x e ∪ range (ball E e.1 (!e.2)) := by
  have parts : plate E (drop E x e).1 (drop E x e).2 =
      plate E x.1 (drop E x e).2 ∪ range (ball E e.1 (!e.2)) := by
    ext y
    constructor
    · rintro ⟨v, ⟨hv, core | caps⟩, rfl⟩
      · exact Or.inl ⟨v, ⟨hv, Or.inl core⟩, rfl⟩
      obtain ⟨b, hb⟩ := mem_iUnion.mp caps
      obtain ⟨t, z, rfl⟩ := mem_iUnion.mp hb
      by_cases present : b.val ∈ x.1
      · have same : b.val = e.1 := by_contra fun ne => b.property ⟨present, ne⟩
        have ne : t ≠ e.2 := by
          intro eq
          apply hv.2
          change ConnectedComponents.mk _ = vertex E e.1 e.2
          rw [cap_vertex, same, eq]
        have opp : t = !e.2 := by revert ne; cases t <;> cases e.2 <;> simp
        exact Or.inr ⟨z, by rw [same, opp]; rfl⟩
      · exact Or.inl ⟨_, ⟨hv, Or.inr (mem_iUnion.mpr
          ⟨⟨b.val, present⟩, mem_iUnion.mpr ⟨t, z, rfl⟩⟩)⟩, rfl⟩
    · rintro (⟨v, ⟨hv, core | caps⟩, rfl⟩ | ⟨z, rfl⟩)
      · exact ⟨v, ⟨hv, Or.inl core⟩, rfl⟩
      · obtain ⟨b, hb⟩ := mem_iUnion.mp caps
        exact ⟨v, ⟨hv, Or.inr (mem_iUnion.mpr ⟨⟨b.val, fun h => b.property h.1⟩, hb⟩)⟩, rfl⟩
      · refine ⟨E.capping.cap (e.1, !e.2) z, ⟨?_, Or.inr (mem_iUnion.mpr
          ⟨⟨e.1, fun h => h.2 rfl⟩, mem_iUnion.mpr ⟨!e.2, z, rfl⟩⟩)⟩, rfl⟩
        rw [mem_preimage, cap_vertex]
        exact far E x e hx leaf
  rw [stage, space, parts, rest]
  ac_rfl

end Poincare.Prune
