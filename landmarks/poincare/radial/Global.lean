import Off
import Join

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E) (v w : Speed)

def SmoothJoin [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (G : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x) (hx : Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  FitsAtSpeed E e.1 e.2 v → FitsAtSpeed E e.1 (!e.2) w →
    ∃ D : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E x,
      ∀ p, D p = G p

theorem glue (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∀
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (G : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
      Marked E e.1 e.2 (single E (node E e)) (tip E x e) c →
      Marked E e.1 (!e.2) (drop E x e) (rest E x e) d →
      Runs E x e c d v w G → SmoothOff E x e c d G hx → SmoothJoin E x e v w c d G hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have := Patches.smooth E (single E (node E e)) (singleton_good E _)
  have := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  intro _ _ c d G left right updated old
  obtain ⟨f, g, l, r⟩ := updated
  let t := Interiors.turn E e.1 e.2
  let _ := csChartedSpace c d t.toHomeomorph
  unfold SmoothJoin
  intro _ _ near far
  apply diffeo G
  intro q
  by_cases hit : (G q).val ∈ ports E e
  · rcases hit with hit | hit
    · exact join_port E e.1 e.2 v x _ hx (singleton_good E _) G _ leaf.mem
        (fun h => h.elim) near c left (inl c d t.toHomeomorph)
        (ThreeManifold.ConnectedSum.interiorLeft_isLocalDiffeomorph' c d t) f l q hit
    exact join_port E e.1 (!e.2) w x _ hx (preserved E x e hx leaf) G _ leaf.mem
      (fun h => h.2 rfl) far d right (inr c d t.toHomeomorph)
      (ThreeManifold.ConnectedSum.interiorRight_isLocalDiffeomorph' c d t) g r q hit
  exact old q hit

/-- info: 'Poincare.Radial.glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms glue

end Poincare.Radial
