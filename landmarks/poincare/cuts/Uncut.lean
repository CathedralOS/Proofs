namespace Poincare.Extinction
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

theorem diagram {A B C X Y : Type u}
    (i : A → B) (v : B → X) (c : B → Y) (g : A → C) (w : C → Y)
    (src : Function.Injective (v ∘ i)) (cap : Function.Injective c)
    (commutes : ∀ a, w (g a) = c (i a)) : Function.Injective g :=
  fun {x y} => Transported.diagram_injective A B C X Y i v c g w Eq Eq Eq Eq Eq
    @src @cap (fun _ _ => congrArg v) (fun _ _ => congrArg w)
    commutes (fun _ _ _ _ h k p => h.symm.trans (p.trans k)) x y

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def Hit (C : ConnectedComponents M.Carrier) : Prop :=
  ∃ a : E.tubes.Index, ∃ x ∈ E.tubes.removedBand a, ConnectedComponents.mk x = C

section
local instance coreCharts : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core :=
  E.capping.coreCharts

local instance coreSmooth : IsManifold (𝓡∂ 3) ∞ E.tubes.core :=
  E.capping.coreSmooth

-- The derivative of the inclusion into the core is injective because its composite
-- with the core inclusion into M is the inclusion of an open component.
theorem uncut_component (C : ConnectedComponents M.Carrier) (miss : ¬ Hit E C) :
    ∃ K, Nonempty ((M.component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (E.capped.component K).Carrier) := by
  have inside (x : (M.component C).Carrier) : x.val ∈ E.tubes.core := by
    intro hx
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hx
    exact miss ⟨a, x.val, ha, x.property⟩
  let i : (M.component C).Carrier → E.tubes.core := fun x => ⟨x.val, inside x⟩
  let v : E.tubes.core → M.Carrier := Subtype.val
  have hi : ContMDiff (𝓡 3) (𝓡∂ 3) ∞ i := by
    intro x
    rw [ContMDiffAt.iff_comp_isImmersionAt (φ := v)
      (E.capping.core_induced.isImmersion.isImmersionAt (i x))]
    exact ⟨(continuous_subtype_val.subtype_mk inside).continuousAt,
      (contMDiff_subtype_val (I := 𝓡 3) (U := M.componentOpen C)).contMDiffAt⟩
  let f := E.capping.coreInclusion ∘ i
  have hf : ContMDiff (𝓡 3) (𝓡 3) ∞ f := E.capping.core_embedding.contMDiff.comp hi
  let x₀ := Classical.arbitrary (M.component C).Carrier
  let K := ConnectedComponents.mk (f x₀)
  have mem (x) : f x ∈ E.capped.componentOpen K :=
    congrArg hf.continuous.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk x) (ConnectedComponents.mk x₀))
  let g : (M.component C).Carrier → (E.capped.component K).Carrier := fun x => ⟨f x, mem x⟩
  have smooth : ContMDiff (𝓡 3) (𝓡 3) ∞ g :=
    (ContMDiff.subtypeVal_comp_iff (E.capped.componentOpen K) _).mp hf
  let w : E.capped.componentOpen K → E.capped.Carrier := Subtype.val
  have hg : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ g := by
    refine Manifold.isLocalDiffeomorph_of_injective_mfderiv g smooth ?_ rfl
    intro x
    refine diagram (mfderiv (𝓡 3) (𝓡∂ 3) i x)
      (mfderiv (𝓡∂ 3) (𝓡 3) v (i x)) (mfderiv (𝓡∂ 3) (𝓡 3) E.capping.coreInclusion (i x))
      _ (mfderiv (𝓡 3) (𝓡 3) w (g x)) ?_
      (E.capping.core_embedding.isImmersion.mfderiv_injective (by simp) (i x)) ?_
    · have inj : Function.Injective (mfderiv (𝓡 3) (𝓡 3) (v ∘ i) x) := by
        intro a b h
        have eq := DifferentialGeometry.mfderiv_subtype_val_apply (I := 𝓡 3) (M.componentOpen C) x
        exact (eq a).symm.trans (h.trans (eq b))
      rw [mfderiv_comp x (E.capping.core_induced.contMDiff.mdifferentiable (by simp) (i x))
        (hi.mdifferentiable (by simp) x)] at inj
      exact inj
    · intro a
      have left := mfderiv_comp x ((contMDiff_subtype_val (I := 𝓡 3) (U := E.capped.componentOpen K)
        (n := ∞)).mdifferentiable (by simp) (g x)) (smooth.mdifferentiable (by simp) x)
      have right := mfderiv_comp x (E.capping.core_embedding.contMDiff.mdifferentiable (by simp) (i x))
        (hi.mdifferentiable (by simp) x)
      exact DFunLike.congr_fun (left.symm.trans right) a
  have full : IsClopen (Set.range g) :=
    ⟨(isCompact_range hg.contMDiff.continuous).isClosed, hg.isOpen_range⟩
  refine ⟨K, ⟨hg.diffeomorphOfBijective ⟨?_, Set.range_eq_univ.mp
    (full.eq_univ (Set.range_nonempty g))⟩⟩⟩
  exact diagram i v E.capping.coreInclusion g w Subtype.val_injective
    E.capping.core_embedding.isEmbedding.injective (fun _ => rfl)

end

def Split (C : ConnectedComponents M.Carrier) : Prop :=
  ∃ (caps : List (ConnectedComponents E.capped.Carrier)) (handles : List Label.{u}),
    (∀ a ∈ handles, Nonempty (a.Carrier ≃ₜ SphereTwoTimesCircle)) ∧
    Nonempty ((M.component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
      (finiteConnectedSum (caps.map E.capped.component ++ handles)).Carrier)

noncomputable def midpoint : Neck.S2 × Set.Icc (-2 : ℝ) 2 :=
  (Classical.arbitrary Neck.S2, ⟨0, by constructor <;> norm_num⟩)

noncomputable def middle (a : E.tubes.Index) : ConnectedComponents M.Carrier :=
  ConnectedComponents.mk (E.tubes.tube a midpoint)

theorem hit_iff (C : ConnectedComponents M.Carrier) :
    Hit E C ↔ ∃ a, middle E a = C := by
  constructor
  · rintro ⟨a, _, ⟨z, _, rfl⟩, rfl⟩
    let : ContractibleSpace (Set.Icc (-2 : ℝ) 2) :=
      (convex_Icc _ _).contractibleSpace ⟨0, by constructor <;> norm_num⟩
    have : SimplyConnectedSpace (Neck.S2 × Set.Icc (-2 : ℝ) 2) := Neck.band
    exact ⟨a, congrArg (E.tubes.tube a).continuous.connectedComponentsMap
      (Subsingleton.elim (ConnectedComponents.mk midpoint) (ConnectedComponents.mk z))⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, _, ⟨midpoint, by simp [midpoint], rfl⟩, rfl⟩

def TubeStep : Prop := ∀ a, Split E (middle E a)

theorem step_iff : Step E ↔ TubeStep E := by
  refine ⟨fun h a => h (middle E a), ?_⟩
  intro split C
  by_cases h : Hit E C
  · obtain ⟨a, rfl⟩ := (hit_iff E C).mp h
    exact split a
  · obtain ⟨K, d⟩ := uncut_component E C h
    exact ⟨[K], [], by simp, d⟩

theorem step_empty [IsEmpty E.tubes.Index] : Step E :=
  (step_iff E).mpr fun a => isEmptyElim a

def TubeHistories : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] [ChartedSpace Model N] [IsManifold (𝓡 3) ∞ N]
    [T2Space N] [CompactSpace N] [ConnectedSpace N] [SimplyConnectedSpace N],
    ∃ T : FiniteCutCapTrace.{u}, Nonempty (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) ∧
      T.poincareControlled ∧ T.extinct ∧ ∀ i, TubeStep (T.transition i)

theorem histories (h : TubeHistories.{u}) : Histories.{u} := by
  intro N _ _ _ _ _ _ _
  obtain ⟨T, d, ctrl, empty, split⟩ := h N
  exact ⟨T, d, ctrl, empty, fun i => (step_iff _).mpr (split i)⟩

end Poincare.Extinction

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_cuts : Extinction.TubeHistories.{0} → PLApproximationManifold.{0} 3 →
    PLSmoothingModelCompact.{0} 3 → Problem.Target :=
  fun h => from_extinction (Extinction.histories h)

/-- info: 'Transported.diagram_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Transported.diagram_injective

/-- info: 'Poincare.Extinction.uncut_component' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extinction.uncut_component

/-- info: 'Poincare.Extinction.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extinction.step_iff

/-- info: 'Poincare.Extinction.step_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Extinction.step_empty

/-- info: 'Poincare.from_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_cuts

run_cmd Replay.paths ``from_cuts [`PoincareAtlas, `PoincareTransport]

end Poincare
