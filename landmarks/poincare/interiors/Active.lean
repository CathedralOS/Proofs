import Embedding

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- An active ball can meet a retained plate only at its attaching sphere.
theorem port_of_plate (D : Edges E) (V : Nodes E) {a : E.tubes.Index} (ha : a ∈ D)
    (s : Bool) (z : Recap.Ball) (h : ball E a s z ∈ plate E D V) :
    ball E a s z ∈ range (strip E a) := by
  obtain ⟨p, ⟨_, hp⟩, heq⟩ := h
  have eq : p = E.capping.cap (a, s) z := (dst_emb E).injective heq
  subst p
  have hit : E.capping.cap (a, s) z ∈ range E.capping.coreInclusion ∩
      range (E.capping.cap (a, s)) :=
    ⟨core_stays E D hp ha s (mem_range_self z), mem_range_self z⟩
  rw [E.capping.core_cap_intersection] at hit
  obtain ⟨q, hq⟩ := hit
  exact ⟨rim s q, (at_end E a s q).trans (congrArg (dst E) hq)⟩

theorem active (x : State E) {p : Ambient E} (hp : p ∈ stage E x) :
    p ∈ blocks E x.1 ↔ p ∈ bands E x.1 := by
  constructor
  · intro hb
    rcases hp with plate_mem | band_mem
    · obtain ⟨a, ha⟩ := mem_iUnion.mp hb
      refine mem_iUnion.mpr ⟨a, ?_⟩
      rcases ha with strip_mem | ball_mem
      · exact strip_mem
      obtain ⟨s, z, rfl⟩ := mem_iUnion.mp ball_mem
      exact port_of_plate E x.1 x.2 a.property s z plate_mem
    exact band_mem
  intro h
  obtain ⟨a, ha⟩ := mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨a, Or.inl ha⟩

theorem aligned (x y : State E) (hx : Good E x) (hy : Good E y)
    {p : Ambient E} (h : p ∈ stage E x) (k : p ∈ stage E y)
    (same : p ∈ bands E x.1 ↔ p ∈ bands E y.1) : Aligned E x y p := by
  have i := Set.disjoint_left.mp (apart E x hx) h
  have j := Set.disjoint_left.mp (apart E y hy) k
  have eq := (active E x h).trans (same.trans (active E y k).symm)
  by_cases hit : p ∈ blocks E x.1
  · exact Or.inl ⟨fun r => r.elim i (Set.disjoint_left.mp (disjoint_blocks E x.1) hit),
      fun r => r.elim j (Set.disjoint_left.mp (disjoint_blocks E y.1) (eq.mp hit))⟩
  exact Or.inr ⟨fun r => r.elim i hit, fun r => r.elim j (mt eq.mpr hit)⟩

end Poincare.Interiors
