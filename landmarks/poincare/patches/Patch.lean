import Cover

namespace Poincare.Patches
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

variable (x : State E)

def Fits {P : Type u} [TopologicalSpace P] (i : C(P, Ambient E))
    (e : OpenPartialHomeomorph (stage E x) P) : Prop :=
  ∀ p ∈ e.source, i (e p) = p.val

-- Work locally, since one of the two open sets may be empty.
theorem patch {P : Type u} [TopologicalSpace P] (i : C(P, Ambient E))
    (emb : Topology.IsEmbedding i) (O : Set (Ambient E)) (ho : IsOpen O)
    (inside : ∀ a, i a ∈ O → i a ∈ stage E x)
    (full : stage E x ∩ O ⊆ range i)
    (p : stage E x) (hp : p.val ∈ O) :
    ∃ e : OpenPartialHomeomorph (stage E x) P, p ∈ e.source ∧ Fits E x i e := by
  let U : TopologicalSpace.Opens P := ⟨i ⁻¹' O, ho.preimage i.continuous⟩
  let f : U → stage E x := fun a => ⟨i a.val, inside a.val a.property⟩
  have ef : Topology.IsEmbedding f := Topology.IsEmbedding.of_comp
    ((i.continuous.comp continuous_subtype_val).subtype_mk _) continuous_subtype_val
    (emb.comp Topology.IsEmbedding.subtypeVal)
  have ran : range f = Subtype.val ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact a.property
    intro hz
    obtain ⟨a, ha⟩ := full ⟨z.property, hz⟩
    exact ⟨⟨a, show i a ∈ O from ha.symm ▸ (show z.val ∈ O from hz)⟩, Subtype.ext ha⟩
  have of' : Topology.IsOpenEmbedding f :=
    ⟨ef, by rw [ran]; exact ho.preimage continuous_subtype_val⟩
  have h : p ∈ range f := by rw [ran]; exact hp
  obtain ⟨a, ha⟩ := h
  let : Nonempty U := ⟨a⟩
  let e := of'.toOpenPartialHomeomorph f
  let j := U.openPartialHomeomorphSubtypeCoe inferInstance
  refine ⟨e.symm.trans j, ⟨?_, mem_univ _⟩, ?_⟩
  · change p ∈ e.target
    rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact ⟨a, ha⟩
  intro z hz
  exact congrArg Subtype.val (e.right_inv hz.1)

end Poincare.Patches
