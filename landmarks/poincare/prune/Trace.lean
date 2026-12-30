import Seams
import Induction

namespace Poincare.Prune
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- The old and new compact subspaces use the very same closed remainder.
-- The three intersections prescribe both attaching spheres of the tube
-- and the sphere at which its replacement ball meets the remainder.
structure Surgery (x : State E) (e : End E) : Prop where
  active : Active E x e
  puncture_eq : tip E x e = dst E '' puncture E e.1 e.2
  tip_compact : IsCompact (tip E x e)
  rest_compact : IsCompact (rest E x e)
  disjoint : Disjoint (tip E x e) (rest E x e)
  source : stage E x = tip E x e ∪ rest E x e ∪ range (strip E e.1)
  target : stage E (drop E x e) = rest E x e ∪ range (ball E e.1 (!e.2))
  cylinder : Topology.IsEmbedding (strip E e.1)
  cap : Topology.IsEmbedding (ball E e.1 (!e.2))
  near : range (strip E e.1) ∩ tip E x e = range (port E e.1 e.2)
  far : range (strip E e.1) ∩ rest E x e = range (port E e.1 (!e.2))
  fill : range (ball E e.1 (!e.2)) ∩ rest E x e = range (port E e.1 (!e.2))
  attach : ∀ p, ball E e.1 (!e.2) (sphereToClosedCell p) =
    strip E e.1 (rim (!e.2) (E.capping.attaching (e.1, !e.2) p))

theorem surgery (x : State E) (e : End E) (hx : Good E x) (leaf : Active E x e) :
    Surgery E x e := by
  refine ⟨leaf, punctured E x e leaf, plate_compact E _ _,
    (plate_compact E _ _).union (bands_compact E _), separate E x e leaf,
    before E x e hx leaf, after E x e hx leaf, strip_emb E _, ball_emb E _ _,
    near_seam E x e hx leaf, far_seam E x e hx leaf, cap_seam E x e hx leaf, ?_⟩
  intro p
  rw [at_cap, at_end]

inductive Run : State E → ℕ → Prop where
  | finish (x : State E) (empty : x.1 = ∅) (k : ConnectedComponents E.capped.Carrier)
      (one : x.2 = {k}) (last : Nonempty (↥(stage E x) ≃ₜ (E.capped.component k).Carrier)) :
      Run x 0
  | step (x : State E) (e : End E) (n : ℕ) (cut : Surgery E x e)
      (rest : Run (drop E x e) n) : Run x (n + 1)

theorem finish (x : State E) (hx : Good E x) (empty : x.1 = ∅) :
    Run E x x.1.ncard := by
  have hc := hx.count
  rw [empty, ncard_empty, zero_add] at hc
  obtain ⟨k, one⟩ := Set.ncard_eq_one.mp hc
  rw [empty, ncard_empty]
  refine Run.finish x empty k one ?_
  rw [stage, empty, one, last]
  exact ⟨((dst_emb E).homeomorphImage (E.capped.componentSet k)).symm⟩

theorem iterate (x : State E) (hx : Good E x) : Run E x x.1.ncard := by
  refine Transported.prune (State E) (End E) ℕ (fun z => z.1.ncard) Nat.succ Eq Nat.lt
    (Good E) (Active E) (drop E) (Surgery E) (Run E)
    (fun _ _ h => Nat.lt_of_succ_le h.le) (fun _ _ _ eq h => eq ▸ h)
    (less E) (preserved E) (surgery E) Run.step (fun z => z.1 = ∅)
    (finish E) ?_ ?_ x hx
  · intro y hy P done step
    rcases y.1.eq_empty_or_nonempty with empty | present
    · exact done empty
    obtain ⟨e, h⟩ := progress E y hy present
    exact step e h
  · intro P step z
    apply (measure (fun y : State E => y.1.ncard)).wf.induction z
    exact fun y ih hy => step y hy ih

theorem decompose (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Nonempty ((M.component (middle E a)).Carrier ≃ₜ ↥(stage E (start E a))) ∧
      Run E (start E a) (localTubes E a).ncard := by
  refine ⟨?_, iterate E _ (begin_good E a h)⟩
  change Nonempty (_ ≃ₜ ↥(space E (localTubes E a) (associated E (middle E a))))
  rw [initial]
  exact ⟨(src_emb E).homeomorphImage _⟩

/-- info: 'Poincare.Prune.surgery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms surgery

/-- info: 'Poincare.Prune.decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms decompose

run_cmd Replay.paths ``decompose [`Ambient, `Space, `Tree, `Replace, `Seams, `Induction, `Recap, `Bridge, `Walk]

end Poincare.Prune
