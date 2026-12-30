import Overlap

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Separation OneTube Prune Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    {x : State E} {e : End E} (q : Surgery E x e)

include q

theorem tip_boundary (z : Recap.Ball) :
    ball E e.1 e.2 z ∈ tip E x e ↔ ‖z.val‖ = 1 := by
  rw [q.puncture_eq]
  constructor
  · rintro ⟨p, hp, eq⟩
    have same : p = E.capping.cap e z := (dst_emb E).injective eq
    subst p
    exact le_antisymm z.property (le_of_not_gt fun lt => hp.2 ⟨z, lt, rfl⟩)
  · intro hz
    refine ⟨E.capping.cap e z, ⟨cap_vertex E e z, ?_⟩, rfl⟩
    rintro ⟨w, hw, eq⟩
    have same : w = z := (ball_emb E e.1 e.2).injective (congrArg (dst E) eq)
    exact (ne_of_lt hw) ((congrArg (fun v : Recap.Ball => ‖v.val‖) same).trans hz)

theorem closed_tip : tip E x e ∪ range (ball E e.1 e.2) =
    dst E '' E.capped.componentSet (node E e) := by
  rw [q.puncture_eq]
  ext y
  constructor
  · rintro (⟨p, hp, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨_, hp.1, rfl⟩
    · exact ⟨_, cap_vertex E e z, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    by_cases h : p ∈ E.capping.cap e '' {z : Recap.Ball | ‖z.val‖ < 1}
    · obtain ⟨z, _, rfl⟩ := h
      exact Or.inr ⟨z, rfl⟩
    · exact Or.inl ⟨p, ⟨hp, h⟩, rfl⟩

theorem bases (h : Simple (stage E x)) : Simple (tip E x e) ∧ Simple (rest E x e) := by
  have meet := simple_overlap E q
  constructor
  · apply collapse (stage E x) (rest E x e) _ (strip E e.1) e.2 q.cylinder
      q.tip_compact q.disjoint.symm
    · rw [union_comm (rest E x e), q.source]
    · rw [q.near, port_strip]
    · exact side _ _ _ h q.rest_compact.isClosed q.tip_compact.isClosed q.disjoint.symm
        (by rw [union_comm]; exact meet)
  · apply collapse (stage E x) (tip E x e) _ (strip E e.1) (!e.2) q.cylinder
      q.rest_compact q.disjoint q.source
    · rw [q.far, port_strip]
    · exact side _ _ _ h q.tip_compact.isClosed q.rest_compact.isClosed q.disjoint meet

-- Replacing the cylinder by the far cap gives the actual next stage.
-- Filling the near side restores exactly one original capped component.
theorem step (h : Simple (stage E x)) :
    Simple (stage E (drop E x e)) ∧ Simple (E.capped.component (node E e)).Carrier := by
  obtain ⟨left, right⟩ := bases E q h
  constructor
  · rw [q.target]
    exact fill _ _ q.cap q.rest_compact (cap_boundary E _ _ _ q.fill) right
  · have full := fill _ _ (ball_emb E e.1 e.2) q.tip_compact (tip_boundary E q) left
    rw [closed_tip E q] at full
    exact transport ((dst_emb E).homeomorphImage _).symm full

end Poincare.Stages
