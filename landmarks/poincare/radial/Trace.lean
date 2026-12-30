import Global

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

def Adjusted (hx : Good E x) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  ∃
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
    Marked E e.1 e.2 (single E (node E e)) (tip E x e) c ∧
    Marked E e.1 (!e.2) (drop E x e) (rest E x e) d ∧
    Realizes E x e c d H ∧
    (∀ p, (H (collarMap c d (Interiors.turn E e.1 e.2) p)).val =
      strip E e.1 (axial E e.1 e.2 p)) ∧
    ∀ v w : Speed, ∃ G, Runs E x e c d v w G ∧
      (∀ p, G (collarMap c d (Interiors.turn E e.1 e.2) p) =
        H (collarMap c d (Interiors.turn E e.1 e.2) p)) ∧
      SmoothOff E x e c d G hx ∧ SmoothJoin E x e v w c d G hx

theorem adjust_step (hx : Good E x) (leaf : Active E x e)
    (built : Rebuilt E x e hx leaf) : Adjusted E x e hx leaf := by
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  obtain ⟨c, d, H, l, r, _, _, model, formula, smooth⟩ := built
  have old := Flanks.exterior E x e hx leaf c d H l r model smooth
  refine ⟨c, d, H, l, r, model, formula, ?_⟩
  intro v w
  obtain ⟨G, updated⟩ := sew_adjusted E x e c d H v w (surgery E x e hx leaf) l r model
  have free := off E x e v w hx leaf c d H G l r model updated old
  exact ⟨G, updated, central E x e c d H v w G l r model updated formula, free,
    glue E x e v w hx leaf c d G l r updated free⟩

theorem along (a : E.tubes.Index) (h : Trivial (M.component (middle E a)).Carrier) :
    Run E (start E a) (localTubes E a).ncard ∧
    ∀ y, Relation.ReflTransGen (Stages.Move E) (start E a) y →
      Ready E y ∧ ∃ hy : Good E y, ∀ e (leaf : Active E y e),
        Prepared E y e hy leaf ∧ Adjusted E y e hy leaf := by
  obtain ⟨run, all⟩ := Cylinder.along E a h
  refine ⟨run, ?_⟩
  intro y path
  obtain ⟨ready, hy, steps⟩ := all y path
  exact ⟨ready, hy, fun e leaf => ⟨(steps e leaf).1, adjust_step E y e hy leaf (steps e leaf).2⟩⟩

/-- info: 'Poincare.Radial.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms along

run_cmd Replay.paths ``along [`Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge, `Walk, `CutsBase]

/-- info: 'Poincare.Radial.fits_of_bicollar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fits_of_bicollar

/-- info: 'Poincare.Radial.speed_at_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms speed_at_port

end Poincare.Radial
