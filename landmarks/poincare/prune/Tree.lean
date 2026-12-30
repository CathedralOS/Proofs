import Space

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

abbrev State := Edges E × Nodes E
abbrev End := E.tubes.Index × Bool

structure Good (x : State E) : Prop where
  bridge : ∀ a ∈ x.1, Bridge E a
  ends : ∀ a ∈ x.1, ∀ s, vertex E a s ∈ x.2
  count : x.2.ncard = x.1.ncard + 1

-- Terminality is relative to the current edges. A surviving vertex can
-- acquire leaf status after any number of incident tubes have been cut.
structure Active (x : State E) (e : End E) : Prop where
  mem : e.1 ∈ x.1
  unique : ∀ b ∈ x.1, ∀ t, vertex E b t = vertex E e.1 e.2 → (b, t) = e

noncomputable def drop (x : State E) (e : End E) : State E :=
  (x.1 \ {e.1}, x.2 \ {vertex E e.1 e.2})

noncomputable def start (a : E.tubes.Index) : State E :=
  (localTubes E a, associated E (middle E a))

theorem begin_good (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Good E (start E a) := by
  refine ⟨?_, ?_, count E a h⟩
  · intro b hb
    have same : middle E b = middle E a := hb
    exact Separation.bridge E b (same.symm ▸ h)
  · exact fun b hb t => (endpoints E a _).mpr ⟨b, hb, t, rfl⟩

theorem progress (x : State E) (hx : Good E x) (present : x.1.Nonempty) :
    ∃ e, Active E x e := by
  let : Finite (ConnectedComponents E.capped.Carrier) := E.capped.finite_components
  let choices : Set (End E) := {e | e.1 ∈ x.1}
  obtain ⟨a, ha⟩ := present
  obtain ⟨⟨b, t⟩, hb, least⟩ := Set.exists_min_image choices
    (fun e => (Side E e.1 e.2).ncard) (Set.toFinite _) ⟨(a, false), ha⟩
  refine ⟨(b, t), hb, ?_⟩
  intro c hc s eq
  by_cases same : c = b
  · subst c
    have ne : vertex E b false ≠ vertex E b true := by
      intro he
      apply hx.bridge b hb
      rw [he]
    change vertex E b s = vertex E b t at eq
    cases s <;> cases t <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  · have sub := smaller E same eq (hx.bridge c hc)
    exact (not_le.mpr (Set.ncard_lt_ncard sub) (least (c, !s) hc)).elim

theorem less (x : State E) (e : End E) (leaf : Active E x e) :
    (drop E x e).1.ncard + 1 = x.1.ncard :=
  Set.ncard_sdiff_singleton_add_one leaf.mem

theorem preserved (x : State E) (e : End E) (hx : Good E x) (leaf : Active E x e) :
    Good E (drop E x e) := by
  let : Finite (ConnectedComponents E.capped.Carrier) := E.capped.finite_components
  refine ⟨fun a ha => hx.bridge a ha.1, ?_, ?_⟩
  · exact fun a ha t => ⟨hx.ends a ha.1 t, fun eq =>
      ha.2 (congrArg Prod.fst (leaf.unique a ha.1 t eq))⟩
  · have count := Set.ncard_sdiff_singleton_add_one (hx.ends _ leaf.mem e.2)
    rw [hx.count] at count
    rw [less E x e leaf]
    exact Nat.succ.inj count

end Poincare.Prune
