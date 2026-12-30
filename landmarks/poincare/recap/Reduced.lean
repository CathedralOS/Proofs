import Fill
import DifferentialGeometry.Topology.Manifold.Attachment.AdjunctionSeparation

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
open DifferentialGeometry.Topology.Manifold.Attachment
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

-- Delete the terminal band as well as the punctured leaf.
noncomputable def base : Set M.Carrier := M.componentSet (middle E a) ∩ trunk E a s

instance base_compact : CompactSpace (base E a s) :=
  isCompact_iff_compactSpace.mp
    (((M.isClosed_componentSet _).inter (closed_trunk E a s)).isCompact)

-- Keep the original parametrization at the surviving end.
noncomputable def attach : C(Neck.S2, base E a s) := by
  let f := (E.tubes.boundarySphere (a, !s)).comp
    ⟨E.capping.attaching (a, !s), (E.capping.attaching (a, !s)).continuous⟩
  have mem (p) : f p ∈ base E a s := by
    let z := E.capping.attaching (a, !s) p
    refine ⟨tube_component E a (z, SphericalTubeSystem.boundaryLevel (!s)), Or.inr ⟨E.tubes.coreBoundarySphere (a, !s) z, ?_, rfl⟩⟩
    intro eq
    have bad := congrArg Prod.snd (term a (!s)
      ((boundary_vertex E (a, !s) z).symm.trans eq))
    cases s <;> contradiction
  exact ⟨fun p => ⟨f p, mem p⟩, f.continuous.subtype_mk _⟩

theorem attach_inj : Function.Injective (attach E a s term) := by
  intro p q eq
  apply (E.capping.attaching (a, !s)).injective
  have h : E.tubes.tube a (E.capping.attaching (a, !s) p, SphericalTubeSystem.boundaryLevel (!s)) =
      E.tubes.tube a (E.capping.attaching (a, !s) q, SphericalTubeSystem.boundaryLevel (!s)) :=
    congrArg (fun x : base E a s => x.val) eq
  exact congrArg Prod.fst ((E.tubes.smooth a).isEmbedding.injective h)

noncomputable abbrev Reduced := AdjunctionSpace sphereToClosedCell (attach E a s term)

noncomputable def retain : C(base E a s, Reduced E a s term) :=
  ⟨adjunctionLower (attach E a s term), continuous_adjunctionLower _ _⟩

noncomputable def disk : C(Ball, Reduced E a s term) :=
  ⟨adjunctionCell _ (attach E a s term), continuous_adjunctionCell _ _⟩

theorem rim_inj : Function.Injective sphereToClosedCell :=
  fun _ _ e => Subtype.ext (congrArg (fun z : Ball => z.val) e)

theorem rim_cont : Continuous sphereToClosedCell := continuous_subtype_val.subtype_mk _

theorem retained_embedding : Topology.IsClosedEmbedding (retain E a s term) :=
  isClosedEmbedding_adjunctionLower _ _ rim_inj (attach_inj E a s term) rim_cont
    (attach E a s term).continuous

theorem disk_embedding : Topology.IsClosedEmbedding (disk E a s term) :=
  isClosedEmbedding_adjunctionCell _ _ rim_inj (attach_inj E a s term) rim_cont
    (attach E a s term).continuous

theorem reduced_t2 : T2Space (Reduced E a s term) :=
  adjunction_t2Space _ _ rim_inj (attach_inj E a s term) rim_cont (attach E a s term).continuous

theorem reduced_compact : CompactSpace (Reduced E a s term) :=
  (isQuotientMap_adjunctionMk sphereToClosedCell (attach E a s term)).surjective.compactSpace
    (continuous_adjunctionMk _ _)

theorem seam (z : Ball) (x : base E a s) :
    disk E a s term z = retain E a s term x ↔
      ∃ p, sphereToClosedCell p = z ∧ attach E a s term p = x :=
  adjunction_cell_eq_lower_iff _ _ (attach_inj E a s term) z x

noncomputable def filling : Filling (Reduced E a s term) where
  base := range (retain E a s term)
  compact := isCompact_range (retain E a s term).continuous
  cap := disk E a s term
  emb := (disk_embedding E a s term).isEmbedding
  cover := by
    intro y
    obtain ⟨z, rfl⟩ := (isQuotientMap_adjunctionMk sphereToClosedCell (attach E a s term)).surjective y
    cases z with
    | inl z => exact Or.inr ⟨z, rfl⟩
    | inr x => exact Or.inl ⟨x, rfl⟩
  seam := by
    intro z
    constructor
    · rintro ⟨x, eq⟩
      obtain ⟨p, rfl, _⟩ := (seam E a s term z x).mp eq.symm
      exact (show ‖p.val‖ = 1 by simpa only [Metric.mem_sphere, dist_zero_right] using p.property)
    · intro h
      let p : Neck.S2 := ⟨z.val, by simpa only [Metric.mem_sphere, dist_zero_right] using h⟩
      exact ⟨attach E a s term p, (adjunction_coherence sphereToClosedCell (attach E a s term) p).symm⟩

theorem reduced_simple (h : Trivial (M.component (middle E a)).Carrier) :
    SimplyConnectedSpace (Reduced E a s term) := by
  let : T2Space (Reduced E a s term) := reduced_t2 E a s term
  apply (filling E a s term).simple
  have : SimplyConnectedSpace (base E a s) := (simple_pieces E a s term h).2.2
  exact (retained_embedding E a s term).isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

end Poincare.Recap
