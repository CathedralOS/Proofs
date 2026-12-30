import Outer
import Center

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E) (v w : Speed)

theorem off (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∀
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)
    (G : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
      Marked E e.1 e.2 (single E (node E e)) (tip E x e) c →
      Marked E e.1 (!e.2) (drop E x e) (rest E x e) d →
      Realizes E x e c d H → Runs E x e c d v w G →
      SmoothOff E x e c d H hx → SmoothOff E x e c d G hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have := Patches.smooth E (single E (node E e)) (singleton_good E _)
  have := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  intro _ _ c d H G left right model updated old
  let t := Interiors.turn E e.1 e.2
  let _ := csChartedSpace c d t.toHomeomorph
  unfold SmoothOff
  intro _ _ z miss
  by_cases hit : (H z).val ∈ regions E e
  · obtain ⟨f, g, l, r⟩ := model
    obtain ⟨f', g', l', r'⟩ := updated
    rcases hit with h | h
    · exact in_ring E e.1 e.2 v x _ hx (singleton_good E _) H G _ leaf.mem
        (fun h => h.elim) rfl c left (inl c d t.toHomeomorph)
        (ThreeManifold.ConnectedSum.interiorLeft_isLocalDiffeomorph' c d t)
        f l f' l' z h (fun bad => miss (Or.inl bad))
    exact in_ring E e.1 (!e.2) w x _ hx (preserved E x e hx leaf) H G _ leaf.mem
      (fun h => h.2 rfl) (far E x e hx leaf) d right (inr c d t.toHomeomorph)
      (ThreeManifold.ConnectedSum.interiorRight_isLocalDiffeomorph' c d t)
      g r g' r' z h (fun bad => miss (Or.inr bad))
  have same := unchanged E x e c d H v w G left right model updated
  rw [same z hit] at miss
  apply Radial.outside z (old z miss)
  have cont := continuous_subtype_val.comp H.continuous
  filter_upwards [cont.continuousAt ((closed_regions E e).isOpen_compl.mem_nhds hit)] with q h
  exact same q h

/-- info: 'Poincare.Radial.off' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms off

end Poincare.Radial
