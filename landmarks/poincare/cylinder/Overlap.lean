import Piece

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient
variable (a : E.tubes.Index) (s : Bool)
    {x y : State E} [ChartedSpace Model (stage E x)] [ChartedSpace Model (stage E y)]
    {L R : Set (Ambient E)}
    {c : BallChart 3 (𝓡 3) (stage E x)} {d : BallChart 3 (𝓡 3) (stage E y)}

theorem avoids {A : Set (Ambient E)}
    (meet : range (strip E a) ∩ A = range (port E a (!s))) (z : Shell) :
    side E a s z ∉ A :=
  fun h => other_port E a s z ((Set.ext_iff.mp meet _).mp ⟨⟨half E a s z, rfl⟩, h⟩)

theorem cross (left : Marked E a s x L c) (right : Marked E a (!s) y R d)
    (f : Piece E a s L c) (g : Piece E a (!s) R d) (disj : Disjoint L R)
    (near : range (strip E a) ∩ L = range (port E a s))
    (far : range (strip E a) ∩ R = range (port E a (!s)))
    (p : c.Punctured) (q : d.Punctured) :
    inl c d (Interiors.turn E a s).toHomeomorph p =
      inr c d (Interiors.turn E a s).toHomeomorph q ↔ f.map p = g.map q := by
  constructor
  · intro h
    obtain ⟨z, rfl, rfl⟩ :=
      (inl_eq_inr_iff c d (Interiors.turn E a s).toHomeomorph p q).mp h
    rw [boundary E a s left f, boundary E a (!s) right g]
    exact (across E a s _ _).mpr ⟨rfl, rfl, (same_direction E a s z _).mp rfl⟩
  intro eq
  have l := (Set.ext_iff.mp f.image _).mp (mem_range_self p)
  have r := (Set.ext_iff.mp g.image _).mp (mem_range_self q)
  have notLeft (w : Shell) : side E a (!s) w ∉ L :=
    avoids E a (!s) (by rw [Bool.not_not]; exact near) w
  rcases l with base | ⟨⟨z, t⟩, l⟩ <;> rcases r with other | ⟨⟨w, u⟩, r⟩
  · exact (Set.disjoint_left.mp disj base (eq.symm ▸ other)).elim
  · exact (notLeft (w, u) ((r.trans eq.symm).symm ▸ base)).elim
  · exact (avoids E a s far (z, t) ((l.trans eq).symm ▸ other)).elim
  obtain ⟨ht, hu, dir⟩ := (across E a s (z, t) (w, u)).mp (l.trans (eq.trans r.symm))
  change t = Interiors.inner at ht
  change u = Interiors.inner at hu
  subst t u
  have lp := f.inj ((boundary E a s left f z).trans l)
  have rq := g.inj ((boundary E a (!s) right g w).trans r)
  rw [← lp, ← rq]
  exact (match_boundary E a s c d z w).mpr dir

end Poincare.Cylinder
