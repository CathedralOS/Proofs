import SingleBall

namespace Poincare.Balls
open Set Metric Topology
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open Straighten
open scoped Manifold

variable {O : Set Model} {A : AtlasOn G O}

/-- A ball with enough space in a given chart for its double. -/
structure Patch {O : Set Model} (A : AtlasOn G O) where
  a : OpenPartialHomeomorph Model Model
  mem : a ∈ A.charts
  c : Model
  r : ℝ
  pos : 0 < r
  fits : ball c (2 * r) ⊆ a.target

def Near (O : Set Model) (q : Model ≃ₜ Model) : Prop :=
  ∀ x ∈ O, dist (q x) x < infDist x Oᶜ / 2

theorem Near.maps {q : Model ≃ₜ Model} (h : Near O q) : MapsTo q O O := by
  intro x hx
  by_contra hy
  have le := infDist_le_dist_of_mem (x := x) (s := Oᶜ) hy
  rw [dist_comm] at le
  exact ((h x hx).trans_le ((half_le_self infDist_nonneg).trans le)).false

namespace Patch
variable (P : Patch A)

noncomputable def window := P.a.source ∩ P.a ⁻¹' ball P.c (P.r / 2)
noncomputable def core := P.a.symm '' closedBall P.c (P.r / 2)
noncomputable def middle := P.a.symm '' closedBall P.c P.r

theorem open_window : IsOpen P.window :=
  P.a.continuousOn.isOpen_inter_preimage P.a.open_source isOpen_ball

theorem small : P.window ⊆ P.core :=
  fun x hx ↦ ⟨P.a x, ball_subset_closedBall hx.2, P.a.left_inv hx.1⟩

theorem dom : closedBall P.c P.r ⊆ P.a.target := (radius P.pos).trans P.fits

theorem core_compact : IsCompact P.core :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (P.a.symm.continuousOn.mono ((inner P.pos).trans P.dom))

theorem middle_compact : IsCompact P.middle :=
  (isCompact_closedBall _ _).image_of_continuousOn (P.a.symm.continuousOn.mono P.dom)

theorem inside : P.middle ⊆ P.a.source := by
  rintro _ ⟨y, hy, rfl⟩
  exact P.a.map_target (P.dom hy)

theorem cover : O ⊆ ⋃ Q : Patch A, Q.window := by
  intro x hx
  obtain ⟨a, ha, hax⟩ := A.exists_mem_source x hx
  obtain ⟨δ, hd, hs⟩ := Metric.isOpen_iff.mp a.open_target (a x) (a.map_source hax)
  have fits : ball (a x) (2 * (δ / 2)) ⊆ a.target := by
    rw [two_mul, add_halves]
    exact hs
  refine mem_iUnion.mpr ⟨⟨a, ha, a x, δ / 2, half_pos hd, fits⟩, ?_⟩
  change x ∈ a.source ∧ a x ∈ ball (a x) (δ / 2 / 2)
  exact ⟨hax, mem_ball_self (half_pos (half_pos hd))⟩

/-- One insertion. Previously regular points in the middle ball are
carried as C. Outside the closed middle ball nothing changes locally. -/
theorem add (step : Relative) {K : Set Model} (hk : IsCompact K)
    (q : Model ≃ₜ Model) (bound : O ⊆ ball 0 1) (near : Near O q) (good : InOneChart A q K) :
    ∃ g : Model ≃ₜ Model, Near O g ∧ InOneChart A g (K ∪ P.core) := by
  let p := P.a.symm.restrOpen (ball P.c (2 * P.r)) isOpen_ball ≫ₕ q.toOpenPartialHomeomorph
  have hs : p.source = ball P.c (2 * P.r) := by
    ext y
    exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨P.fits h, h⟩, trivial⟩⟩
  have im : p.target ⊆ ball 0 1 := by
    intro y hy
    have hx : q.symm y ∈ P.a.source := hy.2.1
    have h := near.maps (A.source_subset _ P.mem hx)
    rw [q.apply_symm_apply] at h
    exact bound h
  let C := P.a '' (K ∩ P.middle)
  have ck := hk.inter P.middle_compact
  have hc : IsCompact C :=
    ck.image_of_continuousOn (P.a.continuousOn.mono (inter_subset_right.trans P.inside))
  have sub : C ⊆ closedBall P.c P.r := by
    rintro _ ⟨x, ⟨_, y, hy, rfl⟩, rfl⟩
    rw [P.a.right_inv (P.dom hy)]
    exact hy
  have reg : ∀ y ∈ C, Regular p y := by
    rintro _ ⟨x, ⟨hx, hm⟩, rfl⟩
    have ha := P.inside hm
    exact good.all P.mem (P.a.map_source ha) (by rw [P.a.left_inv ha]; exact hx)
  obtain ⟨ε, he, slack⟩ := margin P.middle_compact
    (((continuous_infDist_pt Oᶜ).div_const 2).sub (q.continuous.dist continuous_id))
    (fun x hx ↦ sub_pos.mpr (near x (A.source_subset _ P.mem (P.inside hx))))
  obtain ⟨F, fixed, close, regular⟩ := improve step p P.c P.r P.pos hs im C hc sub reg ε he
  have supp : p '' closedBall P.c P.r ⊆ q '' P.middle := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨_, ⟨_, hy, rfl⟩, rfl⟩
  have unchanged {x : Model} (hx : x ∉ P.middle) : F (q x) = q x := by
    apply fixed
    intro h
    obtain ⟨z, hz, heq⟩ := supp h
    exact hx (q.injective heq ▸ hz)
  refine ⟨q.trans F, ?_, ?_⟩
  · intro x hx
    change dist (F (q x)) x < _
    by_cases hm : x ∈ P.middle
    · exact (dist_triangle _ _ x).trans_lt
        (lt_sub_iff_add_lt.mp ((close (q x)).trans_le (slack x hm)))
    rw [unchanged hm]
    exact near x hx
  · intro x hx
    by_cases hm : x ∈ P.middle
    · have ha := P.inside hm
      refine ⟨P.a, P.mem, ha, regular (P.a x) ?_⟩
      rcases hx with hx|⟨y, hy, rfl⟩
      · exact Or.inl ⟨x, ⟨hx, hm⟩, rfl⟩
      rw [P.a.right_inv (P.dom (inner P.pos hy))]
      exact Or.inr hy
    have hxk := hx.resolve_right fun hc ↦ hm (image_mono (inner P.pos) hc)
    obtain ⟨a, ha, hax, hr⟩ := good x hxk
    refine ⟨a, ha, hax, hr.congr ?_⟩
    have cont := a.symm.continuousAt (a.map_source hax)
    have outside : a.symm (a x) ∈ P.middleᶜ := by rw [a.left_inv hax]; exact hm
    filter_upwards [cont (P.middle_compact.isClosed.isOpen_compl.mem_nhds outside)] with z hz
    exact unchanged hz

end Patch
end Poincare.Balls

namespace Poincare.Balls
open Set Metric Topology Filter
open DifferentialGeometry.Topology.Manifold (AtlasOn)
open Straighten

/-- Passing from a ball to the whole compact set uses finitely many
patches, even if the atlas itself is infinite. -/
theorem straighten (step : Relative) {O : Set Model} (ho : IsOpen O) (bound : O ⊆ ball 0 1)
    (A : AtlasOn G O) {K : Set Model} (hk : IsCompact K) (sub : K ⊆ O) :
    ∃ q : Model ≃ₜ Model, Near O q ∧ InOneChart A q K := by
  classical
  obtain ⟨s, cover⟩ := hk.elim_finite_subcover Patch.window Patch.open_window
    (sub.trans (Patch.cover (A := A)))
  have go (t : Finset (Patch A)) :
      ∃ q : Model ≃ₜ Model, Near O q ∧ InOneChart A q (⋃ P ∈ t, P.core) := by
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨Homeomorph.refl _, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · change dist x x < _
        rw [dist_self]
        exact clearance ho bound hx
      simp at hx
    | insert P t _ ih =>
      obtain ⟨q, near, good⟩ := ih
      rw [Finset.set_biUnion_insert, union_comm]
      exact P.add step (t.isCompact_biUnion (fun Q _ ↦ Q.core_compact)) q bound near good
  obtain ⟨q, near, good⟩ := go s
  have hs := cover.trans (iUnion₂_mono fun P _ ↦ P.small)
  exact ⟨q, near, fun x hx ↦ good x (hs hx)⟩

theorem local_of_ball (step : Relative) : Local := by
  intro O ho bound A _ K hk sub _
  obtain ⟨q, near, good⟩ := straighten step ho bound A hk sub
  exact ⟨q.toOpenPartialHomeomorph.restrOpen O ho, univ_inter _, near, good⟩

universe u

theorem smoothing (step : Relative) : Smoothing.{u} :=
  Straighten.smoothing (local_of_ball step)

/-- A one-dimensional control on the meaning of relative smoothing.
Demanding equality at *all* regular points would freeze the cube on a
punctured neighborhood and force its derivative to stay zero. -/
theorem frozen :
    (∀ x : ℝ, x ≠ 0 → HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x ∧ 3 * x ^ 2 ≠ 0) ∧
    (∀ t : ℝ → ℝ, ContinuousAt t 0 → (∀ x, x ≠ 0 → t x = x ^ 3) → HasDerivAt t 0 0) := by
  constructor
  · intro x hx
    exact ⟨by simpa using hasDerivAt_pow 3 x, mul_ne_zero (by norm_num) (pow_ne_zero _ hx)⟩
  intro t ht agree
  let f := fun x : ℝ ↦ x ^ 3
  have hf : HasDerivAt f 0 0 := by simpa [f] using hasDerivAt_pow 3 (0 : ℝ)
  have eq : t =ᶠ[𝓝[≠] (0 : ℝ)] f :=
    eventually_of_mem self_mem_nhdsWithin (fun x hx ↦ agree x hx)
  have hz := tendsto_nhds_unique_of_eventuallyEq
    (ht.tendsto.mono_left nhdsWithin_le_nhds)
    (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) eq
  have same : t = f := funext fun x ↦ by
    by_cases h : x = 0
    · subst x
      exact hz
    exact agree x h
  exact same.symm ▸ hf

/-- info: 'Poincare.Balls.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms smoothing

open Lean in
run_cmd do
  for n in [``frozen, ``improve] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``smoothing, ``Straighten.smoothing), (``smoothing, ``local_of_ball),
      (``local_of_ball, ``straighten), (``straighten, ``Patch.add), (``straighten, ``Patch.cover),
      (``straighten, ``IsCompact.elim_finite_subcover), (``Patch.add, ``improve),
      (``Patch.add, ``margin), (``Patch.add, ``InOneChart.all), (``Patch.add, ``Regular.congr),
      (``improve, ``margin), (``improve, ``Approximation.extend),
      (``margin, ``IsCompact.exists_isMinOn)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} has lost {dst}"

end Poincare.Balls
