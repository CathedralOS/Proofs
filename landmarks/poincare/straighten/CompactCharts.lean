import AtlasStraightening

/-! A version of the compact-overlap induction in AtlasStraightening
valid for any groupoid closed under restriction. A replacement acts on
the incoming chart only. It has to respect the old charts only on open
sets over the protected compact subset. -/

namespace Poincare.Straighten
open Set Metric
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open scoped Manifold

variable {H : StructureGroupoid Model}

def Small {X : Type*} [TopologicalSpace X] {U : Set X} (A : AtlasOn H U) : Prop :=
  A.charts.Finite ∧ ∀ a ∈ A.charts, a.target ⊆ ball (0 : Model) 1

def Replacement (H : StructureGroupoid Model) : Prop :=
  ∀ {O : Set Model}, IsOpen O → O ⊆ ball 0 1 →
    ∀ A : AtlasOn H O, Small A → ∀ {K : Set Model}, IsCompact K → K ⊆ O →
    ∃ F : Model ≃ₜ Model, EqOn F id Oᶜ ∧
      ∀ a ∈ A.charts, ∀ V (ho : IsOpen V), V ⊆ a.target → MapsTo a.symm V K →
        (a.symm ≫ₕ F.toOpenPartialHomeomorph).restrOpen V ho ∈ H

variable [ClosedUnderRestriction H]

section
variable {X : Type*} [TopologicalSpace X] {U : Set X} (A : AtlasOn H U)
  (e : OpenPartialHomeomorph X Model)

/-- Express every old chart in the coordinates of the incoming one. -/
def overlap : AtlasOn H (e.target ∩ e.symm ⁻¹' U) where
  charts := (fun a ↦ e.symm ≫ₕ a) '' A.charts
  source_subset := by
    rintro _ ⟨a, ha, rfl⟩ y hy
    exact ⟨hy.1, A.source_subset _ ha hy.2⟩
  exists_mem_source := by
    intro y hy
    obtain ⟨a, ha, hay⟩ := A.exists_mem_source _ hy.2
    exact ⟨_, ⟨a, ha, rfl⟩, hy.1, hay⟩
  compatible := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    let p := (e.symm ≫ₕ a).symm ≫ₕ (e.symm ≫ₕ b)
    have sub : p.source ⊆ (a.symm ≫ₕ b).source := by
      intro y hy
      have h : e.symm (e (a.symm y)) ∈ b.source := hy.2.2
      rw [e.left_inv hy.1.2] at h
      exact ⟨hy.1.1, h⟩
    refine H.mem_of_eqOnSource
      (closedUnderRestriction' (A.compatible _ ha _ hb) p.open_source) ⟨?_, ?_⟩
    · rw [OpenPartialHomeomorph.restr_source' _ _ p.open_source]
      exact (inter_eq_right.mpr sub).symm
    intro y hy
    change b (e.symm (e (a.symm y))) = b (a.symm y)
    rw [e.left_inv hy.1.2]

theorem Small.overlap_small (h : Small A) : Small (overlap A e) := by
  refine ⟨h.1.image _, ?_⟩
  rintro _ ⟨a, ha, rfl⟩ y hy
  exact h.2 a ha hy.1

end

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Shrink the two domains around protected compact sets before adding
the chart. Only the closed overlap needs to be straightened. -/
theorem join (h : Replacement H) {U : Set X} (hU : IsOpen U)
    (A : AtlasOn H U) (small : Small A) (e : OpenPartialHomeomorph X Model)
    (he : e.target ⊆ ball 0 1) {C D : Set X}
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsCompact D) (hDe : D ⊆ e.source) :
    ∃ V : Set X, IsOpen V ∧ C ∪ D ⊆ V ∧ ∃ B : AtlasOn H V, Small B := by
  obtain ⟨L, hl, cl, lu⟩ := hC.exists_isOpen_closure_subset (hU.mem_nhdsSet.mpr hCU)
  obtain ⟨R, hr, dr, re⟩ := hD.exists_isOpen_closure_subset (e.open_source.mem_nhdsSet.mpr hDe)
  let K := e '' (closure L ∩ closure R)
  let O := e.target ∩ e.symm ⁻¹' U
  have ho : IsOpen O := e.symm.continuousOn.isOpen_inter_preimage e.open_target hU
  have hk : IsCompact K :=
    (isClosed_closure.inter isClosed_closure).isCompact.image_of_continuousOn
      (e.continuousOn.mono (inter_subset_right.trans re))
  have sub : K ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨e.map_source (re hx.2), ?_⟩
    change e.symm (e x) ∈ U
    rw [e.left_inv (re hx.2)]
    exact lu hx.1
  obtain ⟨F, fixed, fit⟩ := h ho (inter_subset_left.trans he)
    (overlap A e) (Small.overlap_small A e small) hk sub
  let b := e.restrOpen R hr ≫ₕ F.toOpenPartialHomeomorph
  have target : b.target ⊆ ball 0 1 := by
    intro y hy
    have hfe : F.symm y ∈ e.target := hy.2.1
    by_cases hmem : y ∈ O
    · exact he hmem.1
    have inv := F.symm_apply_apply y
    rw [fixed hmem, id_eq] at inv
    rw [inv] at hfe
    exact he hfe
  let B : AtlasOn H b.source := AtlasOn.ofOpenPartialHomeomorph b
  have good : ∀ a' ∈ (A.restrict hl).charts, ∀ b' ∈ B.charts, a'.symm ≫ₕ b' ∈ H := by
    rintro _ ⟨a, ha, rfl⟩ b' hb
    change b' = b at hb
    rw [hb]
    let f := (a.restrOpen L hl).symm ≫ₕ b
    have subV : f.source ⊆ (e.symm ≫ₕ a).target :=
      fun _ hy ↦ ⟨hy.1.1, hy.2.1.1⟩
    have core : MapsTo (e.symm ≫ₕ a).symm f.source K :=
      fun y hy ↦ ⟨a.symm y, ⟨subset_closure hy.1.2, subset_closure hy.2.1.2⟩, rfl⟩
    have hf := fit _ ⟨a, ha, rfl⟩ f.source f.open_source subV core
    apply H.mem_of_eqOnSource hf
    refine ⟨?_, fun _ _ ↦ rfl⟩
    ext y
    exact ⟨fun hy ↦ ⟨⟨subV hy, trivial⟩, hy⟩, fun hy ↦ hy.2⟩
  refine ⟨(U ∩ L) ∪ b.source, (hU.inter hl).union b.open_source, ?_,
    (A.restrict hl).union B good, (small.1.image _).union (finite_singleton b), ?_⟩
  · intro x hx
    exact hx.imp (fun hc ↦ ⟨hCU hc, cl hc⟩) (fun hd ↦ ⟨⟨hDe hd, dr hd⟩, trivial⟩)
  · intro a ha
    rcases ha with ⟨a', ha', rfl⟩|ha
    · exact fun _ hy ↦ small.2 a' ha' hy.1
    change a = b at ha
    rw [ha]
    exact target

variable [ChartedSpace Model X]

theorem compact_atlas (h : Replacement H) : ∃ A : AtlasOn H (univ : Set X), Small A := by
  classical
  choose e he hu using fun x : X ↦ Approximation.unit_chart x
  have choose_core (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ (e x).source := by
    obtain ⟨V, hv, hx, hs⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      ((e x).open_source.mem_nhdsSet.mpr (singleton_subset_iff.mpr (he x)))
    exact ⟨V, hv, hx (mem_singleton x), hs⟩
  choose core hcore hmem hsub using choose_core
  have key (s : Finset X) : ∃ U : Set X, IsOpen U ∧ (⋃ x ∈ s, closure (core x)) ⊆ U ∧
      ∃ A : AtlasOn H U, Small A := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨∅, isOpen_empty, by simp, AtlasOn.empty _, finite_empty, fun _ h ↦ (notMem_empty _ h).elim⟩
    | insert x s _ ih =>
      obtain ⟨U, ho, hs, A, small⟩ := ih
      rw [Finset.set_biUnion_insert, union_comm]
      exact join h ho A small (e x) (hu x) (s.isCompact_biUnion (fun _ _ ↦ isClosed_closure.isCompact))
        hs isClosed_closure.isCompact (hsub x)
  obtain ⟨s, _, cover⟩ := (isCompact_univ (X := X)).elim_nhds_subcover core
    (fun x _ ↦ (hcore x).mem_nhds (hmem x))
  obtain ⟨U, _, hs, A, small⟩ := key s
  have full : U = univ := univ_subset_iff.mp (cover.trans
    ((iUnion₂_mono fun _ _ ↦ subset_closure).trans hs))
  exact ⟨A.congr full, small⟩

end

end Poincare.Straighten
