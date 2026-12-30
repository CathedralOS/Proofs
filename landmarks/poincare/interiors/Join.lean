import Pair

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (a : E.tubes.Index) (s : Bool)

def Matching (x y : State E) [ChartedSpace Model (stage E x)] [ChartedSpace Model (stage E y)]
    (c : BallChart 3 (𝓡 3) (stage E x)) (d : BallChart 3 (𝓡 3) (stage E y)) : Prop :=
  ∀ u v,
    ConnectedSumQuotient.inl c d (turn E a s).toHomeomorph u =
      ConnectedSumQuotient.inr c d (turn E a s).toHomeomorph v ↔
    ∃ p q, u.val.val = annulus E a s (p, inner) ∧ v.val.val = annulus E a (!s) (q, inner) ∧
      E.capping.attaching (a, s) p = E.capping.attaching (a, !s) q

-- Characterize every identification of points from different summands.
-- In particular these include no interior points of either closed base.
theorem exact_matching {x y : State E} [ChartedSpace Model (stage E x)] [ChartedSpace Model (stage E y)]
    {L R : Set (Ambient E)} {c : BallChart 3 (𝓡 3) (stage E x)}
    {d : BallChart 3 (𝓡 3) (stage E y)} (left : Marked E a s x L c)
    (right : Marked E a (!s) y R d) : Matching E a s x y c d := by
  intro u v
  constructor
  · intro h
    obtain ⟨p, rfl, rfl⟩ := (ConnectedSumQuotient.inl_eq_inr_iff c d (turn E a s).toHomeomorph u v).mp h
    exact ⟨p, turn E a s p, left.inner_eq p, right.inner_eq _,
      (same_direction E a s p _).mp rfl⟩
  rintro ⟨p, q, l, r, same⟩
  have lu : u = c.boundaryMap p := Subtype.ext (Subtype.ext (l.trans (left.inner_eq p).symm))
  have rv : v = d.boundaryMap q := Subtype.ext (Subtype.ext (r.trans (right.inner_eq q).symm))
  rw [lu, rv]
  exact (match_boundary E a s c d p q).mpr same

variable (x : State E) (e : End E)

def Pair (hx : Good E x) (leaf : Active E x e) : Prop :=
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  ∃ (c : BallChart 3 (𝓡 3) (stage E (single E (node E e))))
    (d : BallChart 3 (𝓡 3) (stage E (drop E x e))),
    Marked E e.1 e.2 (single E (node E e)) (tip E x e) c ∧
    Marked E e.1 (!e.2) (drop E x e) (rest E x e) d ∧
    Matching E e.1 e.2 (single E (node E e)) (drop E x e) c d

theorem pair (hx : Good E x) (leaf : Active E x e) : Pair E x e hx leaf := by
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  have cut := surgery E x e hx leaf
  have near : stage E (single E (node E e)) = tip E x e ∪ range (ball E e.1 e.2) :=
    (Prune.last E (node E e)).trans (Stages.closed_tip E cut).symm
  obtain ⟨c, left⟩ := mark E e.1 e.2 (single E (node E e)) (singleton_good E _) _
    (fun h => h.elim) rfl near (near_fill E x e cut)
  obtain ⟨d, right⟩ := mark E e.1 (!e.2) (drop E x e) (preserved E x e hx leaf) _
    (fun h => h.2 rfl) (far E x e hx leaf) cut.target cut.fill
  exact ⟨c, d, left, right, exact_matching E e.1 e.2 left right⟩

end Poincare.Interiors
