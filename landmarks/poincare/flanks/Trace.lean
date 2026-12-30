import Global

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

def Extended (hx : Good E x) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  ∃
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
    Marked E e.1 e.2 (single E (node E e)) (tip E x e) c ∧
    Marked E e.1 (!e.2) (drop E x e) (rest E x e) d ∧
    Realizes E x e c d H ∧ SmoothCollar E x e c d H hx ∧
    SmoothOff E x e c d H hx ∧ Upgrade E x e c d H hx

theorem extend (hx : Good E x) (leaf : Active E x e)
    (built : Rebuilt E x e hx leaf) : Extended E x e hx leaf := by
  obtain ⟨c, d, H, l, r, _, _, model, _, smooth⟩ := built
  have off := exterior E x e hx leaf c d H l r model smooth
  exact ⟨c, d, H, l, r, model, smooth, off, upgrade E x e hx leaf c d H l r model off⟩

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e),
        Prepared E y e hy leaf ∧ Extended E y e hy leaf := by
  obtain ⟨run, all⟩ := Cylinder.along E a h
  refine ⟨run, ?_⟩
  intro y path
  obtain ⟨ready, hy, steps⟩ := all y path
  exact ⟨ready, hy, fun e leaf => ⟨(steps e leaf).1, extend E y e hy leaf (steps e leaf).2⟩⟩

/-- info: 'Poincare.Flanks.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Flanks
