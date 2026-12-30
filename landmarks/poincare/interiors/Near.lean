import Far

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E) (e : End E)

noncomputable def single (k : ConnectedComponents E.capped.Carrier) : State E := (∅, {k})

theorem singleton_good (k : ConnectedComponents E.capped.Carrier) : Good E (single E k) :=
  ⟨fun _ h => h.elim, fun _ h => h.elim, by simp [single]⟩

theorem near_fill (q : Surgery E x e) :
    range (ball E e.1 e.2) ∩ tip E x e = range (port E e.1 e.2) := by
  rw [Stages.port_ball]
  ext y
  constructor
  · rintro ⟨⟨z, rfl⟩, h⟩
    have hz := (Stages.tip_boundary E q z).mp h
    let p : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    exact ⟨p, rfl⟩
  rintro ⟨p, rfl⟩
  refine ⟨mem_range_self (sphereToClosedCell p), (Stages.tip_boundary E q _).mpr ?_⟩
  exact (show ‖p.val‖ = 1 by simpa only [Metric.mem_sphere, dist_zero_right] using p.property)

noncomputable def fromNear :=
  delete E x (rest E x e ∪ range (strip E e.1))
    (((plate_compact E _ _).union (bands_compact E _)).union
      (isCompact_range (strip E e.1).continuous))

theorem detached (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E x hx
    let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
    ∃ f : fromNear E x e ≃ₘ⟮𝓡 3, 𝓡 3⟯ uncap E (single E (node E e)) e.1 e.2,
      ∀ p, (f p).val.val = p.val.val := by
  have q := surgery E x e hx leaf
  have source : stage E x = rest E x e ∪ tip E x e ∪ range (strip E e.1) := by
    rw [union_comm (rest E x e), q.source]
  have target : stage E (single E (node E e)) = tip E x e ∪ range (ball E e.1 e.2) :=
    (Prune.last E (node E e)).trans (Stages.closed_tip E q).symm
  refine restrict E x (single E (node E e)) hx (singleton_good E _)
    (q.rest_compact.union (isCompact_range (strip E e.1).continuous))
    (isCompact_range (ball E e.1 e.2).continuous)
    (complements source target q.disjoint.symm (q.near.trans (near_fill E x e q).symm)) ?_
  intro p h
  constructor
  · intro hit
    have stay := (remaining E x e (p := p) (fun bad => h.2 (Or.inr bad))).mp hit
    exact (h.2 (Or.inl (Or.inr stay))).elim
  intro hit
  obtain ⟨b, _⟩ := mem_iUnion.mp hit
  exact b.property.elim

/-- info: 'Poincare.Interiors.detached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms detached

end Poincare.Interiors
