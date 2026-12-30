import Delete

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E) (e : End E)

-- Every other active cylinder belongs to the closed remainder.
theorem remaining {p : Ambient E} (miss : p ∉ range (strip E e.1)) :
    p ∈ bands E x.1 ↔ p ∈ bands E (drop E x e).1 := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    have ne : a.val ≠ e.1 := fun eq => miss (eq ▸ ha)
    exact mem_iUnion.mpr ⟨⟨a.val, a.property, ne⟩, ha⟩
  intro h
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨⟨a.val, a.property.1⟩, ha⟩

noncomputable def fromFar :=
  delete E x (tip E x e ∪ range (strip E e.1))
    ((plate_compact E _ _).union (isCompact_range (strip E e.1).continuous))

noncomputable def uncap (a : E.tubes.Index) (s : Bool) :=
  delete E x (range (ball E a s)) (isCompact_range (ball E a s).continuous)

theorem unchanged (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∃ f : fromFar E x e ≃ₘ⟮𝓡 3, 𝓡 3⟯ uncap E (drop E x e) e.1 (!e.2),
      ∀ p, (f p).val.val = p.val.val := by
  have q := surgery E x e hx leaf
  exact restrict E x (drop E x e) hx (preserved E x e hx leaf)
    (q.tip_compact.union (isCompact_range (strip E e.1).continuous))
    (isCompact_range (ball E e.1 (!e.2)).continuous)
    (complements q.source q.target q.disjoint (q.far.trans q.fill.symm))
    (fun _ h => remaining E x e (fun hit => h.2 (Or.inr hit)))

/-- info: 'Poincare.Interiors.unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms unchanged

end Poincare.Interiors
