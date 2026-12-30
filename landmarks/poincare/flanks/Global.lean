import Attach

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

def Upgrade [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x) (hx : Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  Compatible E e.1 e.2 ∧ Compatible E e.1 (!e.2) ↔
    ∃ D : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯ stage E x,
      ∀ p, D p = H p

theorem upgrade (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∀
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
      Marked E e.1 e.2 (single E (node E e)) (tip E x e) c →
      Marked E e.1 (!e.2) (drop E x e) (rest E x e) d →
      Realizes E x e c d H → SmoothOff E x e c d H hx → Upgrade E x e c d H hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have := Patches.smooth E (single E (node E e)) (singleton_good E _)
  have := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  intro _ _ c d H left right model smooth
  obtain ⟨f, g, l, r⟩ := model
  let t := Interiors.turn E e.1 e.2
  let _ := csChartedSpace c d t.toHomeomorph
  unfold Upgrade
  intro _ _
  have first := attach E e.1 e.2 x _ hx (singleton_good E _) H _ leaf.mem
    (fun h => h.elim) c left (inl c d t.toHomeomorph)
    (ThreeManifold.ConnectedSum.interiorLeft_isLocalDiffeomorph' c d t) f l
  have second := attach E e.1 (!e.2) x _ hx (preserved E x e hx leaf) H _ leaf.mem
    (fun h => h.2 rfl) d right (inr c d t.toHomeomorph)
    (ThreeManifold.ConnectedSum.interiorRight_isLocalDiffeomorph' c d t) g r
  constructor
  · rintro ⟨near, far⟩
    apply diffeo H
    intro v
    by_cases hit : (H v).val ∈ ports E e
    · exact hit.elim (first.mp near v) (second.mp far v)
    exact smooth v hit
  rintro ⟨D, eq⟩
  have reg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
    rw [← show (D : _ → _) = H from funext eq]
    exact D.isLocalDiffeomorph
  exact ⟨first.mpr (fun v _ => reg v), second.mpr (fun v _ => reg v)⟩

/-- info: 'Poincare.Flanks.upgrade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms upgrade

end Poincare.Flanks
