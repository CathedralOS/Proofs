import Tubes

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

noncomputable def cut : Set (Reduced E a s term) :=
  (⋃ b : remaining E a, tube E a s term b '' {z : Tube | -1 < z.2.val ∧ z.2.val < 1})ᶜ

def kept : Set (base E a s) := {x | x.val ∈ E.tubes.core}

-- Cutting all surviving tubes gives exactly the surviving original core
-- together with the replacement ball at the deleted cylinder's far end.
theorem cut_eq : cut E a s term =
    retain E a s term '' kept E a s ∪ range (disk E a s term) := by
  ext y
  constructor
  · intro hy
    rcases (filling E a s term).cover y with ⟨x, rfl⟩ | hit
    · refine Or.inl ⟨x, ?_, rfl⟩
      intro gone
      obtain ⟨b, z, hz, eq⟩ := Set.mem_iUnion.mp gone
      have ne : b ≠ a := by
        rintro rfl
        have mem : x.val ∈ E.tubes.removedBand b := ⟨z, hz, eq⟩
        rw [← open_overlap E b s] at mem
        exact mem.2 (Or.inr x.property.2)
      have src : middle E b = middle E a := (tube_component E b z).symm.trans
        ((congrArg ConnectedComponents.mk eq).trans x.property.1)
      let i : remaining E a := ⟨b, src, ne⟩
      refine hy (Set.mem_iUnion.mpr ⟨i, z, hz, ?_⟩)
      exact congrArg (retain E a s term) (Subtype.ext eq : liftTube E a s term i z = x)
    · exact Or.inr hit
  · intro hy gone
    obtain ⟨b, z, hz, rfl⟩ := Set.mem_iUnion.mp gone
    rcases hy with ⟨x, hx, eq⟩ | hit
    · have same : x = liftTube E a s term b z := (retained_embedding E a s term).injective eq
      exact hx (Set.mem_iUnion.mpr ⟨b.val, z, hz, congrArg Subtype.val same.symm⟩)
    · exact Set.disjoint_left.mp (tube_disk E a s term b) (mem_range_self z) hit

end Poincare.Recap
