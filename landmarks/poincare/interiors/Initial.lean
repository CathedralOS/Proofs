import Component

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Both ends of a strip belong to its original component. An inactive
-- block touching the source through a cap must touch at one of these ends.
theorem source_block (a : E.tubes.Index) (p : M.Carrier) (hp : src E p ∈ block E a) :
    ConnectedComponents.mk p = middle E a := by
  rcases hp with ⟨z, e⟩ | caps
  · have eq : band E a z = p := (src_emb E).injective e
    exact (congrArg ConnectedComponents.mk eq.symm).trans (tube_component E a z.val)
  obtain ⟨s, z, e⟩ := mem_iUnion.mp caps
  obtain ⟨q, _, hq⟩ := (Prune.mixed E p (E.capping.cap (a, s) z)).mp e.symm
  have hit : E.capping.cap (a, s) z ∈ range E.capping.coreInclusion ∩
      range (E.capping.cap (a, s)) := ⟨⟨q, hq⟩, mem_range_self z⟩
  rw [E.capping.core_cap_intersection] at hit
  obtain ⟨w, hw⟩ := hit
  have eq : band E a (rim s w) = p :=
    (src_emb E).injective ((at_end E a s w).trans ((congrArg (dst E) hw).trans e))
  exact (congrArg ConnectedComponents.mk eq.symm).trans (tube_component E a (rim s w).val)

theorem initial (a : E.tubes.Index) (trivial : Trivial (M.component (middle E a)).Carrier) :
    let _ := Patches.atlas E (start E a) (begin_good E a trivial)
    ∃ f : (M.component (middle E a)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E (start E a),
      ∀ p, (f p).val = src E p.val := by
  have h := begin_good E a trivial
  refine component E _ h (P := M) _ (src_emb E) (middle E a) (Prune.initial E a) ?_
  intro _ p
  apply original E _ h p
  rintro (out | hit)
  · exact Set.disjoint_left.mp (apart E _ h) p.property out
  have mem : p.val ∈ src E '' M.componentSet (middle E a) :=
    (Set.ext_iff.mp (Prune.initial E a) p.val).mp p.property
  obtain ⟨z, hz, eq⟩ := mem
  obtain ⟨b, hb⟩ := mem_iUnion.mp hit
  exact b.property ((source_block E b.val z (eq.symm ▸ hb)).symm.trans hz)

/-- info: 'Poincare.Interiors.initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms initial

/-- info: 'Poincare.Interiors.terminal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms terminal

end Poincare.Interiors
