import Support

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (x : State E) (e : End E)

noncomputable def regions := region E e.1 e.2 ∪ region E e.1 (!e.2)

theorem closed_regions : IsClosed (regions E e) :=
  ((compact_region E _ _).union (compact_region E _ _)).isClosed

theorem avoids_center (s : Bool) (p : CollarDomain) :
    strip E e.1 (axial E e.1 e.2 p) ∉ region E e.1 s := by
  rintro ⟨z, hz, hit⟩
  have eq : level s z.2 = signed e.2 p.2.val :=
    congrArg (fun q : Band => q.val.2.val) ((strip_emb E e.1).injective hit)
  change 1 / 2 ≤ z.2.val at hz
  have h := p.2.property
  cases s <;> cases he : e.2 <;> simp [level, signed, he] at eq <;> linarith [h.1, h.2]

variable
    [ChartedSpace Model (stage E (single E (node E e)))]
    [ChartedSpace Model (stage E (drop E x e))]
    (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e)))
    (H : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)
    (v w : Speed)
    (G : ConnectedSumQuotient c d (Interiors.turn E e.1 e.2).toHomeomorph ≃ₜ stage E x)
    (left : Marked E e.1 e.2 (single E (node E e)) (tip E x e) c)
    (right : Marked E e.1 (!e.2) (drop E x e) (rest E x e) d)
    (model : Realizes E x e c d H) (updated : Runs E x e c d v w G)
include left right model updated

theorem unchanged (q) (h : (H q).val ∉ regions E e) : G q = H q := by
  obtain ⟨f, g, l, r⟩ := model
  obtain ⟨f', g', l', r'⟩ := updated
  apply Subtype.ext
  obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := jointly_surjective c d (Interiors.turn E e.1 e.2).toHomeomorph q
  · rw [l', l]
    rw [l] at h
    exact unaffected E _ _ v left f f' _ (fun h' => h (Or.inl h'))
  rw [r', r]
  rw [r] at h
  exact unaffected E _ _ w right g g' _ (fun h' => h (Or.inr h'))

theorem central
    (formula : ∀ p, (H (collarMap c d (Interiors.turn E e.1 e.2) p)).val =
      strip E e.1 (axial E e.1 e.2 p)) (p : CollarDomain) :
    G (collarMap c d (Interiors.turn E e.1 e.2) p) =
      H (collarMap c d (Interiors.turn E e.1 e.2) p) := by
  apply unchanged E x e c d H v w G left right model updated
  rw [formula]
  exact fun h => h.elim (avoids_center E e _ p) (avoids_center E e _ p)

end Poincare.Radial
