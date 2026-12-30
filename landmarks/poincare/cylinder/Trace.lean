import Atlas

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient

variable (x : State E) (e : End E)

def Rebuilt (hx : Good E x) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  ∃ (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
    Marked E e.1 e.2 (single E (node E e)) (tip E x e) c ∧
    Marked E e.1 (!e.2) (drop E x e) (rest E x e) d ∧
    Calibrated E e.1 e.2 (single E (node E e)) c ∧
    Calibrated E e.1 (!e.2) (drop E x e) d ∧
    Realizes E x e c d H ∧
    (∀ p, (H (collarMap c d (Interiors.turn E e.1 e.2) p)).val =
      strip E e.1 (axial E e.1 e.2 p)) ∧
    SmoothCollar E x e c d H hx

theorem rebuild (hx : Good E x) (leaf : Active E x e) : Rebuilt E x e hx leaf := by
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have := Patches.smooth E (single E (node E e)) (singleton_good E _)
  have := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  have cut := surgery E x e hx leaf
  have near : stage E (single E (node E e)) = tip E x e ∪ range (ball E e.1 e.2) :=
    (Prune.last E (node E e)).trans (Stages.closed_tip E cut).symm
  obtain ⟨c, left, l⟩ := normalize E e.1 e.2 (single E (node E e)) (singleton_good E _) _
    (fun h => h.elim) rfl near (near_fill E x e cut)
  obtain ⟨d, right, r⟩ := normalize E e.1 (!e.2) (drop E x e) (preserved E x e hx leaf) _
    (fun h => h.2 rfl) (far E x e hx leaf) cut.target cut.fill
  obtain ⟨H, model⟩ := assemble E x e c d cut left right
  exact ⟨c, d, H, left, right, l, r, model, formula E x e c d H l r model,
    seam E x e c d H l r model hx leaf⟩

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e),
        Prepared E y e hy leaf ∧ Rebuilt E y e hy leaf := by
  obtain ⟨_, run, all⟩ := Interiors.along E a h
  refine ⟨run, ?_⟩
  intro y path
  obtain ⟨ready, hy, steps⟩ := all y path
  exact ⟨ready, hy, fun e leaf => ⟨steps e leaf, rebuild E y e hy leaf⟩⟩

/-- info: 'Poincare.Cylinder.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

end Poincare.Cylinder
