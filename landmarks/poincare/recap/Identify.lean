import Core

namespace Poincare.Recap
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Remainder Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)
    (term : Terminal E a s)

-- Two copies of the surviving core, in the new cut and the original output.
noncomputable def old : C(kept E a s, E.capped.Carrier) :=
  ⟨fun x => E.capping.coreInclusion ⟨x.val.val, x.property⟩, E.capping.coreInclusion.continuous.comp
    ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

noncomputable def copy : C(kept E a s, cut E a s term) := by
  have mem (x : kept E a s) : retain E a s term x.val ∈ cut E a s term := by
    rw [cut_eq]
    exact Or.inl ⟨x.val, x.property, rfl⟩
  exact ⟨fun x => ⟨_, mem x⟩, ((retain E a s term).continuous.comp continuous_subtype_val).subtype_mk mem⟩

noncomputable def plug : C(Ball, cut E a s term) := by
  have mem (z : Ball) : disk E a s term z ∈ cut E a s term := by
    rw [cut_eq]
    exact Or.inr (mem_range_self z)
  exact ⟨fun z => ⟨_, mem z⟩, (disk E a s term).continuous.subtype_mk mem⟩

theorem compatible (z : Ball) (x : kept E a s) :
    plug E a s term z = copy E a s term x ↔ E.capping.cap (a, !s) z = old E a s x := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  let u : E.tubes.core := ⟨x.val.val, x.property⟩
  constructor
  · intro eq
    obtain ⟨p, rfl, same⟩ := (seam E a s term z x.val).mp (congrArg Subtype.val eq)
    rw [E.capping.boundary_eq]
    exact congrArg E.capping.coreInclusion
      (Subtype.ext (congrArg (fun y : base E a s => y.val) same) : _ = u)
  · intro eq
    have hit : old E a s x ∈ range E.capping.coreInclusion ∩ range (E.capping.cap (a, !s)) :=
      ⟨⟨u, rfl⟩, z, eq⟩
    rw [E.capping.core_cap_intersection] at hit
    obtain ⟨q, hq⟩ := hit
    let p := (E.capping.attaching (a, !s)).symm q
    have h : E.tubes.coreBoundarySphere (a, !s) (E.capping.attaching (a, !s) p) = u := by
      rw [show E.capping.attaching (a, !s) p = q from (E.capping.attaching (a, !s)).apply_symm_apply q]
      exact E.capping.core_embedding.isEmbedding.injective hq
    apply Subtype.ext
    refine (seam E a s term z x.val).mpr ⟨p, ?_, Subtype.ext (congrArg (fun x : E.tubes.core => x.val) h)⟩
    apply (E.capping.cap_embedding _).isEmbedding.injective
    rw [E.capping.boundary_eq, h]
    exact eq.symm

theorem identifies :
    ∃ f : C(cut E a s term, E.capped.Carrier), Topology.IsClosedEmbedding f ∧
      (∀ x, f (copy E a s term x) = old E a s x) ∧
      (∀ z, f (plug E a s term z) = E.capping.cap (a, !s) z) ∧
      range f = range (old E a s) ∪ range (E.capping.cap (a, !s)) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  let : CompactSpace (kept E a s) :=
    isCompact_iff_compactSpace.mp (E.capping.core_compact.isClosed.preimage continuous_subtype_val).isCompact
  let : T2Space (Reduced E a s term) := reduced_t2 E a s term
  let : CompactSpace (cut E a s term) := isCompact_iff_compactSpace.mp (by
    rw [cut_eq]
    exact (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (kept E a s))
      |>.image (retain E a s term).continuous).union (isCompact_range (disk E a s term).continuous))
  have cover (y : cut E a s term) :
      y ∈ range (copy E a s term) ∨ ∃ _ : Unit, y ∈ range (plug E a s term) := by
    have hy := (Set.ext_iff.mp (cut_eq E a s term) y.val).mp y.property
    rcases hy with ⟨x, hx, eq⟩ | ⟨z, eq⟩
    · exact Or.inl ⟨⟨x, hx⟩, Subtype.ext eq⟩
    · exact Or.inr ⟨(), z, Subtype.ext eq⟩
  have ic : Function.Injective (copy E a s term) :=
    fun _ _ e => Subtype.ext ((retained_embedding E a s term).injective (congrArg Subtype.val e))
  have ip : Function.Injective (plug E a s term) :=
    fun _ _ e => (disk_embedding E a s term).injective (congrArg Subtype.val e)
  obtain ⟨f, core, cap⟩ := glue (copy E a s term) (fun _ : Unit => plug E a s term)
    (old E a s) (fun _ => E.capping.cap (a, !s)) ic (fun _ => ip)
    (fun _ _ ne => (ne (Subsingleton.elim _ _)).elim) cover
    (fun _ x z e => ((compatible E a s term z x).mp e.symm).symm)
  have inj : Function.Injective f := by
    intro y w eq
    rcases cover y with ⟨x, rfl⟩ | ⟨_, z, rfl⟩ <;>
      rcases cover w with ⟨v, rfl⟩ | ⟨_, t, rfl⟩
    · rw [core, core] at eq
      have same : (⟨x.val.val, x.property⟩ : E.tubes.core) = ⟨v.val.val, v.property⟩ :=
        E.capping.core_embedding.isEmbedding.injective eq
      exact congrArg (copy E a s term) (Subtype.ext (Subtype.ext (congrArg (fun x : E.tubes.core => x.val) same)))
    · rw [core, cap ()] at eq
      exact ((compatible E a s term t x).mpr eq.symm).symm
    · rw [cap (), core] at eq
      exact (compatible E a s term z v).mpr eq
    · rw [cap (), cap ()] at eq
      exact congrArg (plug E a s term) ((E.capping.cap_embedding _).isEmbedding.injective eq)
  refine ⟨f, f.continuous.isClosedEmbedding inj, core, cap (), ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    rcases cover x with ⟨v, rfl⟩ | ⟨_, t, rfl⟩
    · exact Or.inl ⟨v, (core v).symm⟩
    · exact Or.inr ⟨t, (cap () t).symm⟩
  · rintro (⟨x, rfl⟩ | ⟨z, rfl⟩)
    · exact ⟨_, core x⟩
    · exact ⟨_, cap () z⟩

end Poincare.Recap
