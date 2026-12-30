import WidthObservation

/- Slabwise analogue of the surgery comparison in DifferentialGeometry
   260d78bde1734eea2c25ed8b015c254d680f481f, ObservedWidthDini.lean.
   Widths, scalar values and geometric estimates are still inputs. -/
namespace Poincare.Width
open DifferentialGeometry.Topology Extinction Set Filter Real
open scoped Topology
noncomputable section
universe u

namespace Observation

variable {H : ℝ} (T : Observation.{u} H)

/-- An event belongs to the outgoing slab. The last slab includes H,
    including when the last event occurs exactly at H. -/
def interval (i : Fin (T.eventCount + 1)) : Set ℝ :=
  {t | T.time i ≤ t ∧ t ≤ H ∧ ∀ j, i < j → t < T.time j}

theorem starts (i : Fin (T.eventCount + 1)) : T.time i ∈ T.interval i :=
  ⟨le_rfl, T.bounded i, fun _ h => T.time_strictMono h⟩

theorem covered {t : ℝ} (ht : t ∈ Icc 0 H) : ∃ i, t ∈ T.interval i := by
  let s := Finset.univ.filter fun i => T.time i ≤ t
  have hs : s.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, T.time_zero.trans_le ht.1⟩⟩
  obtain ⟨i, hi, last⟩ := s.exists_max_image T.time hs
  refine ⟨i, (Finset.mem_filter.mp hi).2, ht.2, fun j hj => ?_⟩
  by_contra! h
  exact (T.time_strictMono hj).not_ge (last j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

theorem unique {i j} {t : ℝ} (hi : t ∈ T.interval i) (hj : t ∈ T.interval j) : i = j := by
  rcases lt_trichotomy i j with lt | eq | gt
  · exact ((hi.2.2 j lt).not_ge hj.1).elim
  · exact eq
  · exact ((hj.2.2 i gt).not_ge hi.1).elim

theorem near {i t} (ht : t ∈ T.interval i) :
    ∀ᶠ y in 𝓝 t, ∀ j, i < j → y < T.time j := by
  refine eventually_all.mpr fun j => ?_
  by_cases h : i < j
  · exact (eventually_lt_nhds (ht.2.2 j h)).mono fun _ hy _ => hy
  · exact Eventually.of_forall fun _ hj => (h hj).elim

theorem regular {i t} (ht : t ∈ T.interval i) (he : t ∉ T.eventTimes) :
    T.interval i ∈ 𝓝[Icc 0 H] t := by
  have lo : ∀ᶠ y in 𝓝[Icc 0 H] t, T.time i ≤ y := by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [T.time_zero]
      filter_upwards [self_mem_nhdsWithin] with y h using h.1
    · have lt := lt_of_le_of_ne ht.1 (fun h => he ⟨j, h⟩)
      exact (eventually_gt_nhds lt).filter_mono nhdsWithin_le_nhds |>.mono fun _ h => h.le
  filter_upwards [lo, self_mem_nhdsWithin, nhdsWithin_le_nhds (T.near ht)] with y hy hy' late
  exact ⟨hy, hy'.2, late⟩

theorem outgoing {i t} (ht : t ∈ T.interval i) (h : t < H) :
    T.interval i ∈ 𝓝[≥] t := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h),
    nhdsWithin_le_nhds (T.near ht)] with y hy hy' late
  exact ⟨ht.1.trans hy, le_of_lt hy', late⟩

theorem prior (i : Fin T.eventCount) : T.interval i.castSucc ∈ 𝓝[<] (T.time i.succ) := by
  filter_upwards [Ioo_mem_nhdsLT (T.time_strictMono (Fin.castSucc_lt_succ (i := i)))] with y hy
  refine ⟨hy.1.le, hy.2.le.trans (T.bounded _), fun j hj => ?_⟩
  exact hy.2.trans_le (T.time_strictMono.monotone (show i.succ ≤ j from hj))

/-- Half the infimum on this connected component, as in
    RicciFlow/Extinction/Families/Width/Defs.lean. -/
def halfScalar {M : Stage.{u}} (p : ConnectedComponents M.Carrier) (R : M.Carrier → ℝ) : ℝ :=
  sInf (R '' {x | ConnectedComponents.mk x = p}) / 2

/-- Data on an ancestral chain for one survivor. No globally continuous
    width function or Dini inequality is assumed. -/
structure Slabs (c A : ℝ) (terminal : ConnectedComponents T.terminal) where
  component : (i : Fin (T.eventCount + 1)) → ConnectedComponents (T.stage i).Carrier
  last : component (Fin.last T.eventCount) = terminal
  value : Fin (T.eventCount + 1) → ℝ → ℝ
  scalar : (i : Fin (T.eventCount + 1)) → ℝ → (T.stage i).Carrier → ℝ
  initial : value 0 0 ≤ A
  positive : ∀ i, ∀ t ∈ T.interval i, 0 ≤ value i t
  continuous : ∀ i, ContinuousOn (value i) (T.interval i)
  jump : ∀ i : Fin T.eventCount, (value i.succ (T.time i.succ) : EReal) ≤
    liminf (fun s => (value i.castSucc s : EReal)) (𝓝[<] (T.time i.succ))
  lower : ∀ i, ∀ t ∈ T.interval i, t ∉ T.eventTimes →
    ∀ x, -3 / (2 * (t + c)) ≤ scalar i t x
  increment : ∀ i, ∀ t ∈ T.interval i, t < H → ∀ ε > 0, ∃ δ > 0,
    ∀ h ∈ Ioo (0 : ℝ) δ, t + h ∈ T.interval i →
      (value i (t + h) - value i t) / h ≤
        -2 * π - halfScalar (M := T.stage i) (component i) (scalar i t) * value i t + ε

namespace Slabs
variable {H c A : ℝ} {T : Observation.{u} H} {p : ConnectedComponents T.terminal}
variable (R : T.Slabs c A p)

open Classical in
def width (t : ℝ) : ℝ :=
  if ht : t ∈ Icc 0 H then R.value (T.covered ht).choose t else 0

theorem on_interval {i t} (ht : t ∈ T.interval i) : R.width t = R.value i t := by
  have ht' : t ∈ Icc 0 H :=
    ⟨T.time_zero.symm.trans_le ((T.time_strictMono.monotone (Fin.zero_le i)).trans ht.1), ht.2.1⟩
  rw [width, dite_eq_left ht', T.unique (T.covered ht').choose_spec ht]

theorem continuous_paste {i t} (ht : t ∈ T.interval i)
    {s} (hs : T.interval i ∈ 𝓝[s] t) : ContinuousWithinAt R.width s t := by
  refine ((R.continuous i t ht).mono_of_mem_nhdsWithin hs).congr_of_eventuallyEq
    ?_ (R.on_interval ht)
  filter_upwards [hs] with y hy using R.on_interval hy

theorem incoming (i : Fin T.eventCount) :
    (R.width (T.time i.succ) : EReal) ≤
      liminf (fun s => (R.width s : EReal)) (𝓝[<] (T.time i.succ)) := by
  rw [R.on_interval (T.starts i.succ)]
  refine (R.jump i).trans_eq (liminf_congr ?_)
  filter_upwards [T.prior i] with y hy using congrArg (fun z : ℝ => (z : EReal)) (R.on_interval hy).symm

theorem component_bound {i t} (ht : t ∈ T.interval i) (he : t ∉ T.eventTimes) :
    -3 / (4 * (t + c)) ≤ halfScalar (M := T.stage i) (R.component i) (R.scalar i t) := by
  obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe (R.component i)
  unfold halfScalar
  rw [show -3 / (4 * (t + c)) = -3 / (2 * (t + c)) / 2 by rw [div_div]; ring]
  refine div_le_div_of_nonneg_right (le_csInf ?_ ?_) (by norm_num)
  · exact ⟨_, x, hx, rfl⟩
  · rintro _ ⟨y, _, rfl⟩
    exact R.lower i t ht he y

theorem dini {i t} (ht : t ∈ T.interval i) (hs : t < H) (he : t ∉ T.eventTimes) :
    UpperRightDiniLE R.width t (-2 * π + 3 * R.width t / (4 * (t + c))) := by
  intro ε hε
  obtain ⟨δ, hδ, inc⟩ := R.increment i t ht hs ε hε
  have gain := mul_le_mul_of_nonneg_right (R.component_bound ht he) (R.positive i t ht)
  have inside : T.interval i ∈ 𝓝[>] t :=
    nhdsWithin_mono _ Ioi_subset_Ici_self (T.outgoing ht hs)
  filter_upwards [inside, Ioo_mem_nhdsGT (show t < t + δ by linarith)] with y hy h
  rw [slope_def_field, R.on_interval ht, R.on_interval hy]
  have shift : t + (y - t) = y := by ring
  have step := inc (y - t) ⟨sub_pos.mpr h.1, by linarith [h.2]⟩ (by rwa [shift])
  rw [shift] at step
  simp only [div_eq_mul_inv] at gain step ⊢
  linarith

theorem comparison (hc : 0 < c) (hh : 0 < H) :
    ScalarComparisonHypotheses c H T.eventTimes R.width where
  c_pos := hc
  horizon_pos := hh
  finite_events := Set.finite_range _
  events_subset := by
    rintro _ ⟨j, rfl⟩
    exact ⟨T.time_zero.symm.trans_lt (T.time_strictMono (Fin.succ_pos j)), T.bounded _⟩
  nonneg := by
    intro t ht
    obtain ⟨i, hi⟩ := T.covered ht
    rw [R.on_interval hi]
    exact R.positive i t hi
  continuous := by
    intro t ht he
    obtain ⟨i, hi⟩ := T.covered ht
    exact R.continuous_paste hi (T.regular hi he)
  right_continuous := by
    intro t ht
    obtain ⟨i, hi⟩ := T.covered (Ico_subset_Icc_self ht)
    exact R.continuous_paste hi (T.outgoing hi ht.2)
  incoming_jump := by
    rintro _ ⟨i, rfl⟩
    exact R.incoming i
  dini := by
    intro t ht he
    obtain ⟨i, hi⟩ := T.covered (Ico_subset_Icc_self ht)
    exact R.dini hi ht.2 he

end Slabs

theorem records_of_slabs {c A : ℝ} (hc : 0 < c) (hh : 0 < H)
    (tracks : ∀ p, Nonempty (T.Slabs c A p)) : T.Records c A := by
  intro p
  obtain ⟨R⟩ := tracks p
  refine ⟨R.width, R.comparison hc hh, ?_⟩
  have h := T.starts 0
  rw [T.time_zero] at h
  rw [R.on_interval h]
  exact R.initial

end Observation
end
end Poincare.Width
