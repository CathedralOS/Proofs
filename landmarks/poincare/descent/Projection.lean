import Terminal
import Descent

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set Relation
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- Each edge of the b-deleted graph survives deletion of a, or starts
-- at an endpoint of a, at most one step from their common vertex.
theorem projected {a b : E.tubes.Index} {s t : Bool}
    (ne : b ≠ a) (at_end : vertex E b t = vertex E a s) (cut : Bridge E b) :
    Side E b (!t) ⊂ Side E a s := by
  refine Transported.strict_descent _ (OtherEdge E a) (OtherEdge E b)
    (ReflTransGen (OtherEdge E a) (vertex E a s)) (ReflTransGen (OtherEdge E b))
    (vertex E a s) (vertex E b (!t)) (fun _ => ReflTransGen.trans) ?_ ?_
    (fun _ _ path step => path.tail step) ReflTransGen.refl
    ⟨b, ne, t, at_end.symm, rfl⟩ ?_ False _ ?_
  · intro P path
    rw [← at_end] at path
    have back : vertex E b t ∉ Side E b (!t) := by
      simpa only [Bool.not_not] using excludes E cut (!t)
    exact (back path).elim
  · rintro _ _ ⟨e, eb, r, rfl, rfl⟩ P kept lost
    by_cases eq : e = a
    · subst e
      apply lost
      by_cases same : r = s
      · subst r
        exact .refl
      · have opp : s = !r := by cases r <;> cases s <;> simp_all
        exact .single ⟨a, eb, r, rfl, congrArg _ opp⟩
    · exact kept ⟨e, eq, r, rfl, rfl⟩
  · intro v path P start step
    induction path with
    | refl => exact start
    | tail pre e ih => exact step _ _ e pre ih
  · exact fun inc proper => ⟨fun _ => inc _, fun rev => proper (fun _ h => rev h)⟩

end Poincare.Leaf
