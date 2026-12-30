import Collar

namespace Poincare.Stages
open DifferentialGeometry.Topology Extinction Separation OneTube Prune Set
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

theorem port_strip (a : E.tubes.Index) (s : Bool) :
    range (port E a s) = range (strip E a ∘ rim s) :=
  congrArg range (funext fun p => (at_end E a s p).symm)

theorem port_ball (a : E.tubes.Index) (s : Bool) :
    range (port E a s) = range (ball E a s ∘ sphereToClosedCell) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨(E.capping.attaching (a, s)).symm p, by
      rw [Function.comp_apply, at_cap, Diffeomorph.apply_symm_apply]⟩
  · rintro ⟨p, rfl⟩
    exact ⟨_, (at_cap E a s p).symm⟩

theorem cap_boundary (a : E.tubes.Index) (s : Bool) (B : Set (Ambient E))
    (meet : range (ball E a s) ∩ B = range (port E a s)) (z : Recap.Ball) :
    ball E a s z ∈ B ↔ ‖z.val‖ = 1 := by
  rw [port_ball] at meet
  constructor
  · intro h
    obtain ⟨p, hp⟩ := (Set.ext_iff.mp meet _).mp ⟨mem_range_self z, h⟩
    have eq : sphereToClosedCell p = z := (ball_emb E a s).injective hp
    subst z
    exact (show ‖p.val‖ = 1 by simpa only [Metric.mem_sphere, dist_zero_right] using p.property)
  · intro hz
    let p : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using hz⟩
    exact ((Set.ext_iff.mp meet _).mpr ⟨p, rfl⟩).2

variable {x : State E} {e : End E} (q : Surgery E x e)
include q

-- Removing both closed bases leaves exactly the original open cylinder,
-- even when the adjacent vertices have already received replacement balls.
theorem overlap : stage E x \ (tip E x e ∪ rest E x e) =
    src E '' E.tubes.removedBand e.1 := by
  let A := tip E x e ∪ rest E x e
  have meet : range (strip E e.1) ∩ A =
      range (port E e.1 e.2) ∪ range (port E e.1 (!e.2)) := by
    rw [show A = tip E x e ∪ rest E x e from rfl, inter_union_distrib_left, q.near, q.far]
  have ports (y) : y ∈ range (strip E e.1) ∩ A ↔ ∃ t, y ∈ range (port E e.1 t) := by
    rw [meet]
    constructor
    · rintro (p | p)
      · exact ⟨e.2, p⟩
      · exact ⟨!e.2, p⟩
    · rintro ⟨t, p⟩
      by_cases eq : t = e.2
      · exact Or.inl (eq ▸ p)
      have opp : t = !e.2 := by revert eq; cases t <;> cases e.2 <;> simp
      exact Or.inr (opp ▸ p)
  ext y
  constructor
  · rintro ⟨hy, out⟩
    rw [q.source] at hy
    obtain ⟨z, rfl⟩ := hy.resolve_left out
    have avoid (t) : z ≠ rim t z.val.1 := by
      intro eq
      apply out
      exact ((ports _).mpr ⟨t, z.val.1, (at_end E _ _ _).symm.trans
        (congrArg (strip E e.1) eq.symm)⟩).2
    refine ⟨band E e.1 z, ⟨z.val, ⟨lt_of_le_of_ne z.property.1 ?_,
      lt_of_le_of_ne z.property.2 ?_⟩, rfl⟩, rfl⟩
    · exact fun eq => avoid false (Subtype.ext (Prod.ext rfl (Subtype.ext eq.symm)))
    · exact fun eq => avoid true (Subtype.ext (Prod.ext rfl (Subtype.ext eq)))
  · rintro ⟨_, ⟨z, ⟨lo, hi⟩, rfl⟩, rfl⟩
    let w : Band := ⟨z, lo.le, hi.le⟩
    refine ⟨q.source.symm ▸ Or.inr ⟨w, rfl⟩, ?_⟩
    intro h
    obtain ⟨t, p, hp⟩ := (ports (strip E e.1 w)).mp ⟨mem_range_self _, h⟩
    have eq := (src_emb E).injective ((at_end E e.1 t p).trans hp)
    exact E.tubes.boundarySphere_mem_core (e.1, t) p (Set.mem_iUnion.mpr
      ⟨e.1, z, ⟨lo, hi⟩, eq.symm⟩)

theorem simple_overlap : IsSimplyConnected (stage E x \ (tip E x e ∪ rest E x e)) := by
  rw [overlap E q]
  exact (src_emb E).isSimplyConnected_image.mpr (Remainder.interior_band E e.1)

end Poincare.Stages
