import Join

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def Prepared (x : State E) (e : End E) (hx : Good E x) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  (∃ f : (E.capped.component (node E e)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E (single E (node E e)),
    ∀ p, (f p).val = dst E p.val) ∧
  (∃ f : fromNear E x e ≃ₘ⟮𝓡 3, 𝓡 3⟯ uncap E (single E (node E e)) e.1 e.2,
    ∀ p, (f p).val.val = p.val.val) ∧
  (∃ f : fromFar E x e ≃ₘ⟮𝓡 3, 𝓡 3⟯ uncap E (drop E x e) e.1 (!e.2),
    ∀ p, (f p).val.val = p.val.val) ∧
  Pair E x e hx leaf

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    (let _ := Patches.atlas E (start E a) (begin_good E a h)
     ∃ f : (M.component (middle E a)).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E (start E a),
       ∀ p, (f p).val = src E p.val) ∧
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e), Prepared E y e hy leaf := by
  obtain ⟨run, all⟩ := Poincare.Embedding.along E a h
  refine ⟨initial E a h, run, ?_⟩
  intro y path
  obtain ⟨ready, hy, _⟩ := all y path
  exact ⟨ready, hy, fun e leaf => ⟨terminal E _, detached E y e hy leaf,
    unchanged E y e hy leaf, pair E y e hy leaf⟩⟩

/-- info: 'Poincare.Interiors.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Interiors
