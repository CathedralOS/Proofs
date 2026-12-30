import Reduced

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

def remaining := localTubes E a \ {a}

theorem decreases : (remaining E a).ncard + 1 = (localTubes E a).ncard :=
  Set.ncard_sdiff_singleton_add_one (show a ∈ localTubes E a from rfl)

-- The entire original cylinder [-2,2] stays on the surviving side.
-- It avoids the removed band of a and meets the trunk at its midpoint.
include term in
theorem survives (b : remaining E a) (z : Tube) :
    E.tubes.tube b.val z ∈ base E a s := by
  let f := E.tubes.tube b.val
  let U := f ⁻¹' (tipBase E a s)ᶜ
  let V := f ⁻¹' (trunk E a s)ᶜ
  have src (p) : f p ∈ M.componentSet (middle E a) :=
    (tube_component E b.val p).trans b.property.1
  have union (p) : f p ∈ tipBase E a s ∪ trunk E a s := by
    by_contra absent
    have hit : f p ∈ E.tubes.removedBand a := (open_overlap E a s) ▸
      (show f p ∈ M.componentSet (middle E a) \ (tipBase E a s ∪ trunk E a s) from ⟨src p, absent⟩)
    obtain ⟨q, _, eq⟩ := hit
    exact Set.disjoint_left.mp (E.tubes.disjoint b.property.2) (Set.mem_range_self p) ⟨q, eq⟩
  have apart : Disjoint U V := Set.disjoint_left.mpr fun {p} hp hq => (union p).elim hp hq
  have cover : univ ⊆ U ∪ V := by
    intro p _
    by_cases hx : f p ∈ tipBase E a s
    · exact Or.inr (Set.disjoint_left.mp (disjoint_bases E a s term) hx)
    · exact Or.inl hx
  have mid : f midpoint ∈ trunk E a s :=
    Or.inl (Set.mem_iUnion.mpr ⟨⟨b.val, b.property.2⟩, ⟨midpoint, by
      change (0 : ℝ) ∈ Icc (-1 : ℝ) 1
      constructor <;> norm_num⟩, rfl⟩)
  have sub : univ ⊆ U := isPreconnected_univ.subset_left_of_subset_union
    ((closed_tip E a s).isOpen_compl.preimage f.continuous)
    ((closed_trunk E a s).isOpen_compl.preimage f.continuous) apart cover
    ⟨midpoint, trivial, fun h => Set.disjoint_left.mp (disjoint_bases E a s term) h mid⟩
  exact ⟨src z, (union z).resolve_left (sub (mem_univ z))⟩

noncomputable def liftTube (b : remaining E a) : C(Tube, base E a s) :=
  ⟨fun z => ⟨E.tubes.tube b.val z, survives E a s term b z⟩,
    (E.tubes.tube b.val).continuous.subtype_mk _⟩

noncomputable def tube (b : remaining E a) : C(Tube, Reduced E a s term) :=
  (retain E a s term).comp (liftTube E a s term b)

theorem tube_embedding (b : remaining E a) : Topology.IsEmbedding (tube E a s term b) := by
  apply (retained_embedding E a s term).isEmbedding.comp
  exact Topology.IsEmbedding.subtypeVal.of_comp_iff.mp (E.tubes.smooth b.val).isEmbedding

theorem tubes_disjoint :
    Pairwise fun b d => Disjoint (range (tube E a s term b)) (range (tube E a s term d)) := by
  intro b d ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨w, eq⟩
  have same : liftTube E a s term d w = liftTube E a s term b z :=
    (retained_embedding E a s term).injective eq
  exact Set.disjoint_left.mp (E.tubes.disjoint (fun e => ne (Subtype.ext e)))
    (Set.mem_range_self z) ⟨w, congrArg Subtype.val same⟩

theorem tube_disk (b : remaining E a) :
    Disjoint (range (tube E a s term b)) (range (disk E a s term)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z, rfl⟩ ⟨w, eq⟩
  obtain ⟨p, _, e⟩ := (seam E a s term w (liftTube E a s term b z)).mp eq
  exact Set.disjoint_left.mp (E.tubes.disjoint b.property.2)
    (Set.mem_range_self z) ⟨(E.capping.attaching (a, !s) p, SphericalTubeSystem.boundaryLevel (!s)),
      congrArg (fun x : base E a s => x.val) e⟩

end Poincare.Recap
