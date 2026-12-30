import FoldCoordinates

namespace Poincare.Crease.Pieces
open Set Topology Metric
open Straighten
variable (P : Pieces) {p : OpenPartialHomeomorph Model Model}

def Represented (p : OpenPartialHomeomorph Model Model) : Prop :=
  ∃ (a : Data) (A : Model ≃L[ℝ] Model) (b : Model),
    EqOn p (Data.affine A b ∘ a.slide a.peak) p.source

theorem represent (h : P.Fits p) (out : 0 ≤ P.L P.v) (ne : P.v ≠ 0) : Represented p := by
  let a : Data := ⟨P.L, P.d, P.v, out, ⟨P.u, P.normal⟩, ne⟩
  refine ⟨a, P.A, P.b, ?_⟩
  intro x hx
  change p x = P.b + P.A (x + max (P.L x - P.d) 0 • P.v)
  rcases le_total (P.L x) P.d with lo|hi
  · rw [max_eq_right (sub_nonpos.mpr lo), zero_smul, add_zero]
    exact (h x hx).1 lo
  rw [max_eq_left (sub_nonneg.mpr hi)]
  exact ((h x hx).2 hi).trans (P.rank_one x)

/-- If there is no genuine crease we retain the chart as is. Otherwise
one of the two orientations admits an outward rounding. -/
theorem normalize (h : P.Fits p) :
    (∀ x ∈ p.source, Regular p x) ∨ Represented p := by
  by_cases flat : P.v = 0
  · left
    intro x hx
    apply (Data.affine_regular P.A P.b x).congr
    filter_upwards [p.open_source.mem_nhds hx] with y hy
    change p y = P.b + P.A y
    rcases le_total (P.L y) P.d with lo|hi
    · exact (h y hy).1 lo
    rw [(h y hy).2 hi, P.rank_one, flat, smul_zero, add_zero]
  by_cases crossed : ∃ z ∈ p.source, P.L z = P.d
  · right
    by_cases out : 0 ≤ P.L P.v
    · exact P.represent h out flat
    obtain ⟨z, hz, eq⟩ := crossed
    have pos := P.slope h hz eq
    have hv : 1 + P.flip.L P.flip.v = 1 / (1 + P.L P.v) := by
      rw [eq_div_iff pos.ne', mul_comm]
      exact P.reciprocal
    have gt : 1 < 1 + P.flip.L P.flip.v := by
      rw [hv, lt_div_iff₀ pos, one_mul]
      exact add_lt_of_neg_right _ (lt_of_not_ge out)
    have strict : 0 < P.flip.L P.flip.v := by linarith
    refine P.flip.represent (P.flip_fits h) strict.le ?_
    intro zero
    rw [zero, map_zero] at strict
    exact strict.false
  left
  intro x hx
  have ne : P.L x ≠ P.d := fun eq ↦ crossed ⟨x, hx, eq⟩
  rcases lt_or_gt_of_ne ne with lo|hi
  · apply (Data.affine_regular P.A P.b x).congr
    filter_upwards [p.open_source.mem_nhds hx, P.L.continuous.continuousAt
      (Iio_mem_nhds lo)] with y hy hl
    exact (h y hy).1 (le_of_lt hl)
  apply (Data.affine_regular P.B P.c x).congr
  filter_upwards [p.open_source.mem_nhds hx, P.L.continuous.continuousAt
    (Ioi_mem_nhds hi)] with y hy hh
  exact (h y hy).2 (le_of_lt hh)

/-- The conclusion of Balls.Relative for a chart with a single affine
crease. In fact the new chart agrees with the original near C. -/
theorem one_ball (h : P.Fits p)
    (c : Model) (r : ℝ) (hr : 0 < r) (hs : p.source = ball c (2 * r))
    (C : Set Model) (hc : IsCompact C) (sub : C ⊆ closedBall c r)
    (reg : ∀ x ∈ C, Regular p x) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p (p.source \ ball c r) ∧ (∀ x ∈ closedBall c r, dist (t x) (p x) < ε) ∧
      (∀ x ∈ C ∪ closedBall c (r / 2), Regular t x) ∧ (∀ x ∈ C, t =ᶠ[𝓝 x] p) := by
  rcases P.normalize h with all|⟨a, A, b, eq⟩
  · have dom : closedBall c r ⊆ p.source := by rw [hs]; exact Balls.radius hr
    refine ⟨p, rfl, fun _ _ ↦ rfl, ?_, ?_, fun _ _ ↦ Filter.EventuallyEq.rfl⟩
    · intro x _
      rw [dist_self]
      exact he
    intro x hx
    exact all x (dom ((union_subset sub (Balls.inner hr)) hx))
  exact a.localized A b eq c r hr hs C hc sub reg ε he

end Poincare.Crease.Pieces

namespace Poincare.Crease
open Set Metric Topology
open Straighten

private theorem small_domain (e : Model ≃ₜ Model) (he : e 0 = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ball 0 δ ⊆ e ⁻¹' ball 0 1 := by
  have inside : e 0 ∈ ball (0 : Model) 1 :=
    (congrArg (fun y : Model ↦ y ∈ ball (0 : Model) 1) he).mpr (mem_ball_self one_pos)
  exact Metric.isOpen_iff.mp (isOpen_ball.preimage e.continuous) 0 inside

/-- A chart doubling the positive normal coordinate and fixing the
other side. The unit image bound can be met even though the center is
an accumulation point of nondifferentiability. -/
theorem example_chart :
    ∃ (a : Data) (p : OpenPartialHomeomorph Model Model) (r : ℝ),
      0 < r ∧ a.L a.v = 1 ∧ (∀ x, p x = a.slide a.peak x) ∧
      p.source = ball 0 (2 * r) ∧ p.target ⊆ ball 0 1 ∧
      ¬DifferentiableAt ℝ p 0 ∧
      ∀ ε : ℝ, 0 < ε → ∃ y ∈ p.source, y ∈ ball (0 : Model) ε ∧ y ≠ 0 ∧ ¬DifferentiableAt ℝ p y := by
  obtain ⟨u, hu⟩ := exists_ne (0 : Model)
  obtain ⟨L, _, hit⟩ := exists_dual_vector ℝ u (norm_ne_zero_iff.mpr hu)
  change L u = ‖u‖ at hit
  let v := ‖u‖⁻¹ • u
  have unit : L v = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl, map_smul, hit, smul_eq_mul,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have act : v ≠ 0 := by
    intro hz
    rw [hz, map_zero] at unit
    exact zero_ne_one unit
  let a : Data := ⟨L, 0, v, by rw [unit]; exact zero_le_one, ⟨v, unit⟩, act⟩
  let e := a.original.homeo
  have hz : a.height 0 = 0 := by rw [Data.height, map_zero]; exact sub_zero _
  have zero : e 0 = 0 := by
    change (0 : Model) + max (a.height 0) 0 • a.v = 0
    rw [hz, max_self, zero_smul, zero_add]
  obtain ⟨δ, hd, sub⟩ := small_domain e zero
  let p := e.toOpenPartialHomeomorph.restrOpen (ball 0 δ) isOpen_ball
  have dom : p.source = ball 0 δ := univ_inter _
  refine ⟨a, p, δ / 2, half_pos hd, unit, fun _ ↦ rfl, ?_, ?_, a.kink hz, ?_⟩
  · rw [two_mul, add_halves]
    exact dom
  · intro y hy
    have h : e.symm y ∈ ball 0 δ := hy.2
    have hm : e (e.symm y) ∈ ball 0 1 := sub h
    exact (congrArg (fun w : Model ↦ w ∈ ball (0 : Model) 1) (e.apply_symm_apply y)).mp hm
  intro ε he
  obtain ⟨y, hy, ne, bad⟩ := a.nondiscrete 0 hz (min ε δ) (lt_min he hd)
  rw [dom]
  exact ⟨y, ball_subset_ball (min_le_right _ _) hy,
    ball_subset_ball (min_le_left _ _) hy, ne, bad⟩

/-- The non-discrete example admits an arbitrarily small correction
regular on the inner half-ball. -/
theorem example_repaired :
    ∃ (p : OpenPartialHomeomorph Model Model) (r : ℝ),
      0 < r ∧ p.source = ball 0 (2 * r) ∧ p.target ⊆ ball 0 1 ∧
      ¬DifferentiableAt ℝ p 0 ∧
      (∀ ε : ℝ, 0 < ε → ∃ y ∈ p.source, y ∈ ball (0 : Model) ε ∧ y ≠ 0 ∧ ¬DifferentiableAt ℝ p y) ∧
      ∀ ε : ℝ, 0 < ε → ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
        EqOn t p (p.source \ ball 0 r) ∧ (∀ x ∈ closedBall 0 r, dist (t x) (p x) < ε) ∧
        ∀ x ∈ closedBall 0 (r / 2), Regular t x := by
  obtain ⟨a, p, r, hr, _, eq, hs, bound, bad, more⟩ := example_chart
  refine ⟨p, r, hr, hs, bound, bad, more, ?_⟩
  intro ε he
  let A := ContinuousLinearEquiv.refl ℝ Model
  have fits : EqOn p (Data.affine A 0 ∘ a.slide a.peak) p.source := by
    intro x _
    change p x = 0 + a.slide a.peak x
    rw [zero_add, eq x]
  obtain ⟨t, ht, fixed, near, good, _⟩ := a.localized A 0 fits 0 r hr hs ∅
    isCompact_empty (empty_subset _) (fun _ hx ↦ hx.elim) ε he
  exact ⟨t, ht, fixed, near, fun x hx ↦ good x (Or.inr hx)⟩

end Poincare.Crease

namespace Poincare.Crease

/-- info: 'Poincare.Crease.Pieces.one_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pieces.one_ball

/-- info: 'Poincare.Crease.example_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms example_repaired

open Lean in
run_cmd do
  for (src, dst) in [
      (``Pieces.one_ball, ``Pieces.normalize), (``Pieces.one_ball, ``Data.localized),
      (``Pieces.normalize, ``Pieces.slope), (``Pieces.normalize, ``Pieces.reciprocal),
      (``Pieces.normalize, ``Pieces.flip_fits), (``Pieces.normalize, ``Pieces.represent),
      (``Pieces.slope, ``Pieces.rank_one), (``Pieces.represent, ``Pieces.rank_one),
      (``Pieces.reciprocal, ``Pieces.rank_one), (``Data.localized, ``Data.detect),
      (``Data.localized, ``Balls.margin), (``Data.localized, ``Data.admissible),
      (``Data.localized, ``Data.Admissible.homeo), (``Data.localized, ``Data.displacement),
      (``Data.localized, ``Data.inner), (``Data.localized, ``Data.old), (``Data.old, ``Data.away),
      (``Data.inner, ``Data.regular), (``Data.inner, ``rounded_mono), (``Data.detect, ``Data.kink),
      (``Data.admissible, ``cutoff_lip), (``Data.admissible, ``vary),
      (``Data.Admissible.homeo, ``Data.Admissible.inj), (``Data.Admissible.homeo, ``Data.Admissible.onto),
      (``Data.Admissible.homeo, ``Data.Admissible.proper), (``Data.Admissible.inj, ``Data.Admissible.ordered),
      (``example_repaired, ``example_chart), (``example_repaired, ``Data.localized),
      (``example_chart, ``Data.nondiscrete), (``Data.nondiscrete, ``Data.seam_line),
      (``Data.seam_line, ``Data.kink)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    let mut found := body.getUsedConstantsAsSet.contains dst
    -- Lean can lift the proofs of the structure fields into private auxiliaries.
    if src == ``Data.Admissible.homeo then
      for aux in body.getUsedConstants do
        if src.isPrefixOf (privateToUserName aux) then
          let some term := (← getConstInfo aux).value? (allowOpaque := true) | continue
          if term.getUsedConstantsAsSet.contains dst then found := true
    unless found do throwError "Proof of {src} has lost {dst}"
    for forbidden in [``Balls.improve, ``Straighten.smoothing, ``Balls.Relative] do
      if body.getUsedConstantsAsSet.contains forbidden then
        throwError "Unexpected assumption or dependency {forbidden} in {src}"

end Poincare.Crease
