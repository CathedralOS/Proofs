import Terminal

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set Relation
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index)

-- After removing one tube index, every associated vertex is still reachable
-- from one of its two ends. A walk may use the removed tube many times.
theorem after_cut (V : ConnectedComponents E.capped.Carrier) :
    V ∈ associated E (middle E a) ↔ ∃ s, V ∈ Side E a s := by
  rw [associated_iff]
  constructor
  · intro path
    induction path with
    | refl => exact ⟨false, ReflTransGen.refl⟩
    | tail _ step ih =>
      obtain ⟨b, t, rfl, rfl⟩ := step
      by_cases eq : b = a
      · subst b
        exact ⟨!t, ReflTransGen.refl⟩
      · obtain ⟨s, prev⟩ := ih
        exact ⟨s, ReflTransGen.tail prev ⟨b, eq, t, rfl, rfl⟩⟩
  · rintro ⟨s, path⟩
    have start : ReflTransGen (Adj E) (vertex E a false) (vertex E a s) := by
      cases s
      · exact .refl
      · exact .single ⟨a, false, rfl, rfl⟩
    refine start.trans (ReflTransGen.mono ?_ _ _ path)
    rintro _ _ ⟨b, _, t, h, k⟩
    exact ⟨b, t, h, k⟩

theorem remainder {s : Bool} (cut : Bridge E a) (leaf : Terminal E a s) :
    associated E (middle E a) \ {vertex E a s} = Side E a (!s) := by
  ext x
  constructor
  · rintro ⟨hx, ne⟩
    obtain ⟨t, ht⟩ := (after_cut E a x).mp hx
    by_cases h : t = s
    · subst t
      exact (ne (singleton E leaf ▸ ht)).elim
    · have eq : t = !s := by cases s <;> cases t <;> simp_all
      exact eq ▸ ht
  · intro hx
    refine ⟨(after_cut E a x).mpr ⟨!s, hx⟩, ?_⟩
    rintro rfl
    exact excludes E cut (!s) (by simpa only [Bool.not_not] using hx)

theorem remainder_connected {s : Bool} (cut : Bridge E a) (leaf : Terminal E a s)
    {V W} (v : V ∈ associated E (middle E a) \ {vertex E a s})
    (w : W ∈ associated E (middle E a) \ {vertex E a s}) :
    ReflTransGen (OtherEdge E a) V W := by
  rw [remainder E a cut leaf] at v w
  exact (reverse E v).trans w

end Poincare.Leaf
