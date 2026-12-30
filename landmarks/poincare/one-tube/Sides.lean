import Annulus

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

-- Each side now has a hole of radius 1/4 in its cap coordinates.
noncomputable def side : Set E.capped.Carrier :=
  E.capped.componentSet (vertex E a s) \
    E.capping.cap (a, s) '' {z : ClosedCell 3 | ‖z.val‖ < 1 / 4}

abbrev Raw := ↥(puncture E a s) ⊕ Sleeve

noncomputable def includeCore : C(puncture E a s, side E a s) :=
  ⟨fun p => ⟨p.val, p.property.1, by
    rintro ⟨z, (hz : ‖z.val‖ < 1 / 4), eq⟩
    exact p.property.2 ⟨z, show ‖z.val‖ < 1 by linarith, eq⟩⟩, continuous_subtype_val.subtype_mk _⟩

noncomputable def shell : C(Sleeve, side E a s) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  refine ⟨fun z => ⟨E.capping.cap (a, s) (radial E a s z), cap_vertex E _ _, ?_⟩,
    ((E.capping.cap (a, s)).continuous.comp (continuous_radial E a s)).subtype_mk _⟩
  rintro ⟨w, (hw : ‖w.val‖ < 1 / 4), eq⟩
  have same := (E.capping.cap_embedding (a, s)).isEmbedding.injective eq
  rw [same, radial_norm] at hw
  exact (not_lt.mpr (bounds z.2).1) hw

noncomputable def pack : C(Raw E a s, side E a s) :=
  ⟨Sum.elim (includeCore E a s) (shell E a s),
    (includeCore E a s).continuous.sumElim (shell E a s).continuous⟩

noncomputable def embedRaw : C(Raw E a s, Parts E a) :=
  ⟨Sum.elim (fun p => .inl ⟨s, p⟩) (fun z => .inr (half s z)),
    (continuous_inl.comp (continuous_sigmaMk (σ := fun t => ↥(puncture E a t)) (i := s))).sumElim
      (continuous_inr.comp (half s).continuous)⟩

theorem pack_surjective : Function.Surjective (pack E a s) := by
  intro x
  by_cases h : x.val ∈ E.capping.cap (a, s) '' {z : ClosedCell 3 | ‖z.val‖ < 1}
  · obtain ⟨z, _, hz⟩ := h
    have lo : 1 / 4 ≤ ‖z.val‖ := not_lt.mp fun lt => x.property.2 ⟨z, lt, hz⟩
    obtain ⟨w, rfl⟩ := radial_range E a s z lo
    exact ⟨.inr w, Subtype.ext hz⟩
  · exact ⟨.inl ⟨x.val, x.property.1, h⟩, rfl⟩

theorem crossing (p : puncture E a s) (z : Sleeve) :
    includeCore E a s p = shell E a s z ↔ Along E a ⟨s, p⟩ (half s z) := by
  have boundary (h : z.2.val = 1) :
      (shell E a s z).val = attached E a s z.1 := by
    have one : radius z.2 = 1 := by simp [radius, h]; norm_num
    exact congrArg (E.capping.cap (a, s)) (Subtype.ext (by simp [radial, one, sphereToClosedCell]))
  constructor
  · intro eq
    have ge : 1 ≤ ‖(radial E a s z).val‖ := not_lt.mp fun lt =>
      p.property.2 ⟨radial E a s z, lt, congrArg Subtype.val eq.symm⟩
    rw [radial_norm, radius] at ge
    have h : z.2.val = 1 := by linarith [z.2.property.2]
    exact ⟨(half_rim s s z).mpr ⟨rfl, h⟩, (congrArg Subtype.val eq).trans (boundary h)⟩
  · rintro ⟨hz, hp⟩
    exact Subtype.ext (hp.trans (boundary ((half_rim s s z).mp hz).2).symm)

theorem pack_kernel (x y : Raw E a s) :
    pack E a s x = pack E a s y ↔ Join E a (embedRaw E a s x) (embedRaw E a s y) := by
  let : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) := Handle.closedCellChartedSpaceSucc 2
  cases x <;> cases y
  · rename_i p q
    change includeCore E a s p = includeCore E a s q ↔
      (⟨s, p⟩ : Pieces E a) = ⟨s, q⟩
    exact ⟨fun h => congrArg (Sigma.mk s) (Subtype.ext (congrArg
      (fun z : side E a s => z.val) h)), fun h => congrArg (includeCore E a s) (eq_of_heq (Sigma.mk.inj h).2)⟩
  · exact crossing E a s _ _
  · exact eq_comm.trans (crossing E a s _ _)
  · rename_i z w
    have inj : Function.Injective (shell E a s) := fun _ _ h =>
      radial_injective E a s ((E.capping.cap_embedding (a, s)).isEmbedding.injective (congrArg Subtype.val h))
    exact inj.eq_iff.trans (half_injective s).eq_iff.symm

theorem opposite (x : Raw E a false) (y : Raw E a true) :
    Join E a (embedRaw E a false x) (embedRaw E a true y) →
      ∃ z, x = .inr (center z) ∧ y = .inr (center z) := by
  cases x <;> cases y <;> intro h
  · exact ((by decide : false ≠ true) (congrArg Sigma.fst h)).elim
  · exact ((by decide : false ≠ true) ((half_rim true false _).mp h.1).1.symm).elim
  · exact ((by decide : false ≠ true) ((half_rim false true _).mp h.1).1).elim
  · obtain ⟨z, rfl, rfl⟩ := (half_meet _ _).mp h
    exact ⟨z, rfl, rfl⟩

end Poincare.OneTube
