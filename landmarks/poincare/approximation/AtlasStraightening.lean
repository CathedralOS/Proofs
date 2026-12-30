import CutsBase
import Mathlib.Analysis.Normed.Module.Connected

namespace Poincare.Approximation
open Metric Set Topology

section
variable {E : Type*} [NormedAddCommGroup E]
  {O : Set E} {q : OpenPartialHomeomorph E E}

private theorem extend_continuous (g F : E → E)
    (hg : ContinuousOn g O) (hO : IsOpen O) (inside : EqOn F g O)
    (outside : EqOn F id Oᶜ)
    (bound : ∀ x ∈ O, ∀ y ∉ O, dist (g x) y < dist x y + dist x y) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro y
  by_cases hy : y ∈ O
  · exact (hg.continuousAt (hO.mem_nhds hy)).congr
      (Filter.eventually_of_mem (hO.mem_nhds hy) (fun _ h ↦ (inside h).symm))
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε / 2, half_pos hε, ?_⟩
  intro x hx
  rw [outside hy, id_eq]
  by_cases hs : x ∈ O
  · rw [inside hs]
    exact (bound x hs y hy).trans (twice_lt hx)
  rw [outside hs, id_eq]
  exact hx.trans (half_lt_self hε)

private theorem ball_inside (q : OpenPartialHomeomorph E E)
    (near : ∀ x ∈ q.source, dist (q x) x < infDist x q.sourceᶜ / 2)
    {x : E} (hx : x ∈ q.source) :
    q x ∈ ball x (infDist x q.sourceᶜ) ∧ ball x (infDist x q.sourceᶜ) ⊆ q.source := by
  refine ⟨(near x hx).trans_le (half_le_self infDist_nonneg), ?_⟩
  intro y hy
  by_contra h
  have le : infDist x q.sourceᶜ ≤ dist x y := infDist_le_dist_of_mem h
  rw [dist_comm] at le
  exact (not_lt_of_ge le) hy

variable [NormedSpace ℝ E]

/-- Compactness closes up the image at the boundary. Every point and
its image belong to one connected ball inside the domain. -/
theorem fills [ProperSpace E] {c : E} (bounded : q.source ⊆ closedBall c 1)
    (near : ∀ x ∈ q.source, dist (q x) x < infDist x q.sourceᶜ / 2)
    (F : E → E) (hc : Continuous F) (inside : EqOn F q q.source)
    (outside : EqOn F id q.sourceᶜ) : q.target = q.source := by
  have maps (x : E) (hx : x ∈ q.source) : q x ∈ q.source :=
    (ball_inside q near hx).2 (ball_inside q near hx).1
  let K := F '' closedBall c 1
  have hK : IsClosed K := ((isCompact_closedBall c 1).image hc).isClosed
  have sub : q.target ⊆ q.source ∩ K := by
    intro y hy
    have hs := q.map_target hy
    have hm := maps _ hs
    rw [q.right_inv hy] at hm
    exact ⟨hm, q.symm y, bounded hs, (inside hs).trans (q.right_inv hy)⟩
  refine Subset.antisymm (sub.trans inter_subset_left) ?_
  intro x hx
  obtain ⟨hq, hb⟩ := ball_inside q near hx
  have cover : ball x (infDist x q.sourceᶜ) ⊆ q.target ∪ Kᶜ := by
    intro y hy
    by_cases h : y ∈ K
    · obtain ⟨z, _, rfl⟩ := h
      have hz : z ∈ q.source := by
        by_contra hz
        have hm := hb hy
        rw [outside hz, id_eq] at hm
        exact hz hm
      exact Or.inl (by rw [inside hz]; exact q.map_source hz)
    exact Or.inr h
  have dis : Disjoint q.target Kᶜ :=
    Set.disjoint_left.mpr (fun _ ht hk ↦ hk (sub ht).2)
  have connected : IsPreconnected (ball x (infDist x q.sourceᶜ)) := Metric.isPreconnected_ball
  exact connected.subset_left_of_subset_union q.open_target hK.isOpen_compl dis cover
    ⟨q x, hq, q.map_source hx⟩ (mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hq)))

/-- No image assumption is required on the local replacement. -/
theorem extend [ProperSpace E] {c : E} (bounded : q.source ⊆ closedBall c 1)
    (near : ∀ x ∈ q.source, dist (q x) x < infDist x q.sourceᶜ / 2) :
    ∃ F : E ≃ₜ E, EqOn F q q.source ∧ EqOn F id q.sourceᶜ := by
  classical
  let F : E → E := fun x ↦ if x ∈ q.source then q x else x
  let G : E → E := fun x ↦ if x ∈ q.source then q.symm x else x
  have fi : EqOn F q q.source := fun _ h ↦ ite_eq_left h
  have fo : EqOn F id q.sourceᶜ := fun _ h ↦ ite_eq_right h
  have gi : EqOn G q.symm q.source := fun _ h ↦ ite_eq_left h
  have go : EqOn G id q.sourceᶜ := fun _ h ↦ ite_eq_right h
  have hF : Continuous F := by
    apply extend_continuous q F q.continuousOn q.open_source fi fo
    intro x hx y hy
    have h : infDist x q.sourceᶜ ≤ dist x y := infDist_le_dist_of_mem hy
    exact short_leg ((near x hx).trans_le ((half_le_self infDist_nonneg).trans h))
  have same := fills bounded near F hF fi fo
  have inv (x : E) (hx : x ∈ q.source) : x ∈ q.target := same.symm ▸ hx
  have hG : Continuous G := by
    have h : ContinuousOn q.symm q.source := same ▸ q.continuousOn_symm
    apply extend_continuous q.symm G h q.open_source gi go
    intro x hx y hy
    have he := near _ (q.map_target (inv x hx))
    rw [q.right_inv (inv x hx), dist_comm] at he
    exact inverse_estimate he (infDist_le_dist_of_mem hy)
  have left : Function.LeftInverse G F := by
    intro x
    by_cases hx : x ∈ q.source
    · have hm := q.map_source hx
      rw [same] at hm
      rw [fi hx, gi hm, q.left_inv hx]
    rw [fo hx, id_eq, go hx, id_eq]
  have right : Function.RightInverse G F := by
    intro x
    by_cases hx : x ∈ q.source
    · rw [gi hx, fi (q.map_target (inv x hx)), q.right_inv (inv x hx)]
    rw [go hx, id_eq, fo hx, id_eq]
  exact ⟨⟨⟨F, G, left, right⟩, hF, hG⟩, fi, fo⟩

end

/-- Even an arbitrarily small fixed error allows a proper image.
Contraction on (0,1) omits 1−δ. -/
theorem uniform_error {δ : ℝ} (hδ : 0 < δ) (small : δ < 1) :
    ∃ q : OpenPartialHomeomorph ℝ ℝ, q.source = Ioo 0 1 ∧ q.target ⊆ Ioo 0 1 ∧
      (∀ x ∈ q.source, dist (q x) x < δ) ∧ 1 - δ ∈ q.source ∧ 1 - δ ∉ q.target := by
  have pos := sub_pos.mpr small
  let q := (Homeomorph.mulLeft₀ (1 - δ) pos.ne').toOpenPartialHomeomorph.restrOpen
    (Ioo 0 1) isOpen_Ioo
  have src : q.source = Ioo 0 1 := univ_inter _
  have eq (x : ℝ) : q x = (1 - δ) * x := rfl
  have bound (y : ℝ) (hy : y ∈ q.target) : y ∈ Ioo 0 (1 - δ) := by
    have hx := q.map_target hy
    rw [src] at hx
    have ht : q (q.symm y) ∈ Ioo 0 (1 - δ) := by
      rw [eq]
      exact ⟨mul_pos pos hx.1, mul_lt_of_lt_one_right pos hx.2⟩
    rwa [q.right_inv hy] at ht
  refine ⟨q, src, fun y hy ↦ ⟨(bound y hy).1, (bound y hy).2.trans (by linarith)⟩, ?_,
    by rw [src]; exact ⟨pos, by linarith⟩, fun hy ↦ (lt_irrefl _) (bound _ hy).2⟩
  intro x hx
  rw [src] at hx
  rw [Real.dist_eq, eq, show (1 - δ) * x - x = -(δ * x) by ring,
    abs_neg, abs_of_pos (mul_pos hδ hx.1)]
  exact mul_lt_of_lt_one_right hδ hx.2

end Poincare.Approximation

namespace Poincare.Approximation
open Set Metric
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold

abbrev Atlas {X : Type*} [TopologicalSpace X] (U : Set X) := AtlasOn (plGroupoid 3) U

def Small {X : Type*} [TopologicalSpace X] {U : Set X} (A : Atlas U) : Prop :=
  A.charts.Finite ∧ ∀ a ∈ A.charts, a.target ⊆ ball (0 : Model) 1

/-- Approximate the identity on one open subset of the Euclidean unit ball,
with a finite PL atlas there. Only the forward coordinate maps must be PL. -/
def Straightening : Prop :=
  ∀ {O : Set Model}, IsOpen O → O.Nonempty → O ⊆ ball 0 1 →
    ∀ A : Atlas O, Small A →
    ∃ q : OpenPartialHomeomorph Model Model, q.source = O ∧
      (∀ x ∈ O, dist (q x) x < infDist x Oᶜ / 2) ∧
      ∀ a ∈ A.charts, IsPiecewiseAffineOn (a.symm ≫ₕ q) (a.symm ≫ₕ q).source

section
variable {X : Type*} [TopologicalSpace X] {U : Set X} (A : Atlas U)
  (e : OpenPartialHomeomorph X Model)

/-- Express every old chart in the coordinates of the incoming one. -/
def overlap : Atlas (e.target ∩ e.symm ⁻¹' U) where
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
    refine (plGroupoid 3).mem_of_eqOnSource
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
end Poincare.Approximation

namespace Poincare.Approximation
open Set Metric
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Model X]

/-- Shrink around the center in translated coordinates. No metric on X. -/
theorem unit_chart (x : X) :
    ∃ e : OpenPartialHomeomorph X Model, x ∈ e.source ∧ e.target ⊆ ball 0 1 := by
  let a := chartAt Model x
  let b := a ≫ₕ (Homeomorph.addRight (-(a x))).toOpenPartialHomeomorph
  have hx : x ∈ b.source := ⟨mem_chart_source Model x, trivial⟩
  have hz : b x = 0 := add_neg_cancel (a x)
  refine ⟨(b.symm.restrOpen (ball 0 1) isOpen_ball).symm, ⟨hx, ?_⟩, ?_⟩
  · change b x ∈ ball 0 1
    rw [hz]
    exact mem_ball_self zero_lt_one
  exact fun _ hy ↦ hy.2

end Poincare.Approximation

namespace Poincare.Approximation
open Set Metric
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold

/-- The original approximation premise implies the new input by taking
the identity map between the given atlas and the standard chart. -/
theorem of_manifold (hglobal : PLApproximationManifold.{0} 3) : Straightening := by
  intro O ho _ bound A _
  have outside : Oᶜ.Nonempty := by
    apply ssubset_univ_iff_nonempty_compl.mp
    exact ⟨subset_univ _, fun h ↦ NormedSpace.unbounded_univ ℝ Model
      (isBounded_ball.subset (h.trans bound))⟩
  let e := OpenPartialHomeomorph.ofSet O ho
  let B : Atlas O := AtlasOn.ofOpenPartialHomeomorph e
  have positive (x : Model) (hx : x ∈ O) : 0 < infDist x Oᶜ / 2 :=
    half_pos ((ho.isClosed_compl.notMem_iff_infDist_pos outside).mp (notMem_compl_iff.mpr hx))
  obtain ⟨q, hq, ht, near, hp⟩ :=
    plApproximation_of_plApproximationManifold hglobal A B e rfl rfl
      (fun x ↦ infDist x Oᶜ / 2) ((continuous_infDist_pt _).div_const 2).continuousOn positive
  refine ⟨q, hq, near, fun a ha ↦ ?_⟩
  have compatible : a.symm ≫ₕ q ∈ plGroupoid 3 := by
    refine (plGroupoid 3).mem_of_eqOnSource (hp a ha e rfl) ⟨?_, fun _ _ ↦ rfl⟩
    ext y
    constructor
    · intro hy
      have hy' := q.map_source hy.2
      rw [ht] at hy'
      exact ⟨hy.1, hy.2, hy'⟩
    exact fun hy ↦ ⟨hy.1, hy.2.1⟩
  exact (mem_plGroupoid_iff.mp compatible).1

theorem uniform_fails {δ : ℝ} (hδ : 0 < δ) (small : δ < 1) :
    ∃ q : OpenPartialHomeomorph ℝ ℝ, q.source = Ioo 0 1 ∧ q.target ⊆ q.source ∧
      (∀ x ∈ q.source, dist (q x) x < δ) ∧
      ¬∃ F : ℝ ≃ₜ ℝ, EqOn F q q.source ∧ EqOn F id q.sourceᶜ := by
  obtain ⟨q, hs, ht, near, inside, miss⟩ := uniform_error hδ small
  refine ⟨q, hs, by rw [hs]; exact ht, near, ?_⟩
  rintro ⟨F, fi, fo⟩
  obtain ⟨x, hx⟩ := F.surjective (1 - δ)
  by_cases h : x ∈ q.source
  · rw [fi h] at hx
    exact miss (hx ▸ q.map_source h)
  rw [fo h, id_eq] at hx
  exact h (hx.symm ▸ inside)

end Poincare.Approximation

namespace Poincare.Approximation

open Set Metric Topology
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff

/-- A local change of coordinates with a PL condition only over a
prescribed compact subset. Off that subset the map can be non-PL. -/
def CompactStraightening : Prop :=
  ∀ {O : Set Model}, IsOpen O → O ⊆ ball 0 1 →
    ∀ A : Atlas O, Small A → ∀ K : Set Model, IsCompact K → K ⊆ O → K.Nonempty →
    ∃ q : OpenPartialHomeomorph Model Model, q.source = O ∧
      (∀ x ∈ O, dist (q x) x < infDist x Oᶜ / 2) ∧
      ∀ a ∈ A.charts, ∀ y ∈ a.target, a.symm y ∈ K →
        IsPiecewiseAffineWithinAt (q ∘ a.symm) univ y

theorem compact_of_full (h : Straightening) : CompactStraightening := by
  intro O ho hb A small K _ sub ne
  obtain ⟨q, hq, near, pl⟩ := h ho (ne.mono sub) hb A small
  refine ⟨q, hq, near, fun a ha y hy hk ↦ ?_⟩
  have hs : y ∈ (a.symm ≫ₕ q).source := ⟨hy, by change a.symm y ∈ q.source; rw [hq]; exact sub hk⟩
  apply IsPiecewiseAffineWithinAt.of_inter_of_mem_nhds _ ((a.symm ≫ₕ q).open_source.mem_nhds hs)
  rw [univ_inter]
  exact pl a ha y hs

private theorem replace_compact (h : CompactStraightening) {O : Set Model}
    (ho : IsOpen O) (hb : O ⊆ ball 0 1) (A : Atlas O) (small : Small A)
    {K : Set Model} (hk : IsCompact K) (sub : K ⊆ O) :
    ∃ F : Model ≃ₜ Model, EqOn F id Oᶜ ∧
      ∀ a ∈ A.charts, ∀ y ∈ a.target, a.symm y ∈ K →
        IsPiecewiseAffineWithinAt (F ∘ a.symm) univ y := by
  by_cases ne : K.Nonempty
  · obtain ⟨q, hq, near, pl⟩ := h ho hb A small K hk sub ne
    have hs : q.source ⊆ closedBall 0 1 := hq.symm ▸ hb.trans ball_subset_closedBall
    obtain ⟨F, fi, fo⟩ := extend hs (by rw [hq]; exact near)
    rw [hq] at fi fo
    refine ⟨F, fo, fun a ha y hy hyK ↦ ?_⟩
    apply IsPiecewiseAffineWithinAt.of_inter_of_mem_nhds _ (a.open_target.mem_nhds hy)
    apply ((pl a ha y hy hyK).inter_of_mem_nhds (a.open_target.mem_nhds hy)).congr
    intro z hz
    exact fi (A.source_subset a ha (a.map_target hz.2))
  exact ⟨Homeomorph.refl _, fun _ _ ↦ rfl, fun _ _ _ _ hyK ↦ (ne ⟨_, hyK⟩).elim⟩

section
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- Shrink the two domains around protected compact sets before adding
the chart. Only the closed overlap needs to be straightened. -/
theorem join (h : CompactStraightening) {U : Set X} (hU : IsOpen U)
    (A : Atlas U) (small : Small A) (e : OpenPartialHomeomorph X Model)
    (he : e.target ⊆ ball 0 1) {C D : Set X}
    (hC : IsCompact C) (hCU : C ⊆ U) (hD : IsCompact D) (hDe : D ⊆ e.source) :
    ∃ V : Set X, IsOpen V ∧ C ∪ D ⊆ V ∧ ∃ B : Atlas V, Small B := by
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
  obtain ⟨F, fixed, pl⟩ := replace_compact h ho (inter_subset_left.trans he)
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
  let B : Atlas b.source := AtlasOn.ofOpenPartialHomeomorph b
  have good : ∀ a' ∈ (A.restrict hl).charts, ∀ b' ∈ B.charts, a'.symm ≫ₕ b' ∈ plGroupoid 3 := by
    rintro _ ⟨a, ha, rfl⟩ b' hb
    change b' = b at hb
    rw [hb]
    let f := (a.restrOpen L hl).symm ≫ₕ b
    apply mem_plGroupoid_of_isPiecewiseAffineOn
    intro y hy
    have hy' : y ∈ (e.symm ≫ₕ a).target := ⟨hy.1.1, hy.2.1.1⟩
    have hyK : (e.symm ≫ₕ a).symm y ∈ K :=
      ⟨a.symm y, ⟨subset_closure hy.1.2, subset_closure hy.2.1.2⟩, rfl⟩
    have hp := (pl _ ⟨a, ha, rfl⟩ _ hy' hyK).inter_of_mem_nhds (f.open_source.mem_nhds hy)
    rw [univ_inter] at hp
    exact hp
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

theorem compact_atlas (h : CompactStraightening) : ∃ A : Atlas (univ : Set X), Small A := by
  classical
  choose e he hu using fun x : X ↦ unit_chart x
  have choose_core (x : X) : ∃ V, IsOpen V ∧ x ∈ V ∧ closure V ⊆ (e x).source := by
    obtain ⟨V, hv, hx, hs⟩ := (isCompact_singleton (x := x)).exists_isOpen_closure_subset
      ((e x).open_source.mem_nhdsSet.mpr (singleton_subset_iff.mpr (he x)))
    exact ⟨V, hv, hx (mem_singleton x), hs⟩
  choose core hcore hmem hsub using choose_core
  have key (s : Finset X) : ∃ U : Set X, IsOpen U ∧ (⋃ x ∈ s, closure (core x)) ⊆ U ∧
      ∃ A : Atlas U, Small A := by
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

universe u
theorem smoothing_compact (h : CompactStraightening)
    (model : PLSmoothingModelCompact.{u} 3) : Smoothing.{u} := by
  intro M _ _ _ _
  have hsc : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (H := Model) (M := M)
  obtain ⟨A, _⟩ := compact_atlas (X := M) h
  exact plSmoothingCompact_of_plSmoothingModelCompact model A.chartedSpace A.hasGroupoid

/-- info: 'Poincare.Approximation.smoothing_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smoothing_compact

open Lean in
run_cmd do
  for n in [``uniform_error, ``uniform_fails, ``of_manifold, ``extend, ``compact_of_full,
      ``smoothing_compact] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``smoothing_compact, ``compact_atlas),
      (``smoothing_compact, ``plSmoothingCompact_of_plSmoothingModelCompact),
      (``compact_atlas, ``unit_chart), (``compact_atlas, ``join),
      (``join, ``replace_compact), (``join, ``Small.overlap_small),
      (``join, ``mem_plGroupoid_of_isPiecewiseAffineOn), (``replace_compact, ``extend),
      (``extend, ``fills), (``extend, ``short_leg), (``extend, ``inverse_estimate),
      (``of_manifold, ``plApproximation_of_plApproximationManifold)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"
    unless src == ``of_manifold do
      for forbidden in [``of_manifold, ``compact_of_full, ``smoothing_of_PL,
          ``plApproximation_of_plApproximationManifold] do
        if body.getUsedConstantsAsSet.contains forbidden then
          throwError "{src} uses the old input via {forbidden}"

end Poincare.Approximation
