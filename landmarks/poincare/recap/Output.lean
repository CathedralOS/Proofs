import Identify

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

def output : Set E.capped.Carrier :=
  {y | ConnectedComponents.mk y ∈ associated E (middle E a) \ {vertex E a s}}

noncomputable def caps : Set E.capped.Carrier :=
  ⋃ b : remaining E a, ⋃ t : Bool, range (E.capping.cap (b.val, t))

-- Reuse every surviving cap, with its original attaching parametrization.
noncomputable def endPoint (b : remaining E a) (t : Bool) (p : Neck.S2) : cut E a s term :=
  copy E a s term ⟨liftTube E a s term b (p, SphericalTubeSystem.boundaryLevel t),
    E.tubes.boundarySphere_mem_core (b.val, t) p⟩

include term in
theorem exhaust :
    (range (old E a s) ∪ range (E.capping.cap (a, !s))) ∪ caps E a = output E a s := by
  have good (b : E.tubes.Index) (t : Bool) (e : middle E b = middle E a)
      (ne : (b, t) ≠ (a, s)) (z : Ball) : E.capping.cap (b, t) z ∈ output E a s := by
    change ConnectedComponents.mk _ ∈ associated E (middle E a) \ {vertex E a s}
    rw [cap_vertex]
    exact ⟨(endpoints E a _).mpr ⟨b, e, t, rfl⟩, fun h => ne (term b t h)⟩
  ext y
  constructor
  · rintro ((⟨x, rfl⟩ | ⟨z, rfl⟩) | rest)
    · refine ⟨⟨⟨x.val.val, x.property⟩, x.val.property.1, rfl⟩, ?_⟩
      exact fun eq => Set.disjoint_left.mp (disjoint_bases E a s term)
        ⟨⟨x.val.val, x.property⟩, eq, rfl⟩ x.val.property.2
    · exact good a (!s) rfl (by simp) z
    · obtain ⟨b, h⟩ := mem_iUnion.mp rest
      obtain ⟨t, z, rfl⟩ := mem_iUnion.mp h
      exact good b.val t b.property.1 (fun eq => b.property.2 (congrArg Prod.fst eq)) z
  · rintro ⟨⟨u, src, hu⟩, ne⟩
    have all : y ∈ range E.capping.coreInclusion ∪ ⋃ b, range (E.capping.cap b) := by
      rw [E.capping.exhaustive]
      trivial
    obtain ⟨π, base_eq, ends⟩ := source_map E
    have hy : π (ConnectedComponents.mk y) = middle E a :=
      (congrArg π hu.symm).trans ((base_eq u).trans src)
    rcases all with ⟨x, rfl⟩ | balls
    · have label : x.val ∈ base E a s :=
        ⟨(base_eq x).symm.trans hy, Or.inr ⟨x, ne, rfl⟩⟩
      exact Or.inl (Or.inl ⟨⟨⟨x.val, label⟩, x.property⟩, rfl⟩)
    obtain ⟨⟨b, t⟩, z, rfl⟩ := mem_iUnion.mp balls
    have eq := cap_vertex E (b, t) z
    have hb := (ends b t).symm.trans ((congrArg π eq.symm).trans hy)
    by_cases same : b = a
    · subst b
      have different : t ≠ s := by
        rintro rfl
        exact ne eq
      have opp : t = !s := by revert different; cases t <;> cases s <;> simp
      exact Or.inl (Or.inr ⟨z, by rw [opp]⟩)
    exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb, same⟩, mem_iUnion.mpr ⟨t, z, rfl⟩⟩)

end Poincare.Recap
