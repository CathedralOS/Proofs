import Side

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

noncomputable def ports : Set (Ambient E) :=
  range (port E e.1 e.2) ∪ range (port E e.1 (!e.2))

def SmoothOff [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x) (hx : Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  ∀ z, (H z).val ∉ ports E e → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H z

theorem exterior (hx : Good E x) (leaf : Active E x e) :
    let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
    let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
    ∀
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x),
      Marked E e.1 e.2 (single E (node E e)) (tip E x e) c →
      Marked E e.1 (!e.2) (drop E x e) (rest E x e) d →
      Realizes E x e c d H → SmoothCollar E x e c d H hx → SmoothOff E x e c d H hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have := Patches.smooth E (single E (node E e)) (singleton_good E _)
  have := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  intro _ _ c d H left right model seam
  obtain ⟨f, g, l, r⟩ := model
  let t := Interiors.turn E e.1 e.2
  let _ := csChartedSpace c d t.toHomeomorph
  have cut := surgery E x e hx leaf
  unfold SmoothOff
  intro _ _ z miss
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := jointly_surjective c d t.toHomeomorph z
  · obtain ⟨h, eq⟩ := detached E x e hx leaf
    have space := (Prune.last E (node E e)).trans (Stages.closed_tip E cut).symm
    refine flank E e.1 e.2 x _ hx (singleton_good E _) H (tip E x e) (fromNear E x e)
      leaf.mem (fun h => h.elim) rfl space (near_fill E x e cut) h eq c left
      (inl c d t.toHomeomorph) (ThreeManifold.ConnectedSum.interiorLeft_isLocalDiffeomorph' c d t)
      f l ?_ u (fun h => miss (Or.inl h))
    exact fun w => seam _ ⟨_, collarMap_zero_left c d t w⟩
  obtain ⟨h, eq⟩ := unchanged E x e hx leaf
  refine flank E e.1 (!e.2) x _ hx (preserved E x e hx leaf) H (rest E x e) (fromFar E x e)
    leaf.mem (fun h => h.2 rfl) (far E x e hx leaf) cut.target cut.fill h eq d right
    (inr c d t.toHomeomorph) (ThreeManifold.ConnectedSum.interiorRight_isLocalDiffeomorph' c d t)
    g r ?_ u (fun h => miss (Or.inr h))
  intro w
  obtain ⟨v, rfl⟩ := t.surjective w
  exact seam _ ⟨_, collarMap_zero_right c d t v⟩

/-- info: 'Poincare.Flanks.exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exterior

end Poincare.Flanks
