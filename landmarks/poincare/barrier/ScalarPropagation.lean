import Minimum
import WidthEvolution

/- Scalar part of Surgery/Extinction/Families/SlabScalarLowerBarrier.lean
   (differential-geometry, 260d78bde1734eea2c25ed8b015c254d680f481f).
   Terminal scalar convergence can be supplied by a local metric estimate. -/
namespace Poincare.Width.Scalar
open Set Filter
open scoped Topology
universe u

/-- Scalar data for one cut. The terminal values are on a subset of the
    incoming manifold, the new initial values on the outgoing manifold.
    Preservation is required only for nonpositive constant lower bounds. -/
structure Cut {X Y : Type*} (F : ℝ → X → ℝ) (e : ℝ) (G : Y → ℝ) where
  regular : Set X
  terminal : regular → ℝ
  limit : ∀ x : regular, Tendsto (fun s => F s x) (𝓝[<] e) (𝓝 (terminal x))
  preserve : ∀ k : ℝ, k ≤ 0 → (∀ x, k ≤ terminal x) → ∀ y, k ≤ G y

/-- Scalar continuity at a retained point from convergence of the metric,
    first and second derivative errors and a local scalar estimate.
    In the geometric application the three terms are metricDerivNorm q. -/
theorem scalar_limit {e L : ℝ} {f : ℝ → ℝ}
    (error : Fin 3 → ℝ → ℝ)
    (small : ∀ q, Tendsto (error q) (𝓝[<] e) (𝓝 0))
    (estimate : ∃ C : ℝ, ∀ᶠ t in 𝓝[<] e, (∀ q, error q t < 1 / 8) →
      |f t - L| ≤ C * ∑ q, error q t) :
    Tendsto f (𝓝[<] e) (𝓝 L) := by
  obtain ⟨C, near⟩ := estimate
  have ready : ∀ᶠ t in 𝓝[<] e, ∀ q, error q t < 1 / 8 :=
    eventually_all.mpr fun q => (small q).eventually (Iio_mem_nhds (by norm_num))
  have bound : Tendsto (fun t => C * ∑ q, error q t) (𝓝[<] e) (𝓝 0) := by
    simpa [Fin.sum_univ_three] using (((small 0).add (small 1)).add (small 2)).const_mul C
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' bound (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [near, ready] with t h ht
  rw [Real.dist_eq]
  exact h ht

def Cut.of_derivatives {X Y : Type*} {F : ℝ → X → ℝ} {e : ℝ} {G : Y → ℝ}
    (U : Set X) (R : U → ℝ)
    (error : U → Fin 3 → ℝ → ℝ)
    (small : ∀ x q, Tendsto (error x q) (𝓝[<] e) (𝓝 0))
    (estimate : ∀ x : U, ∃ C : ℝ, ∀ᶠ t in 𝓝[<] e, (∀ q, error x q t < 1 / 8) →
      |F t x - R x| ≤ C * ∑ q, error x q t)
    (preserve : ∀ k : ℝ, k ≤ 0 → (∀ x, k ≤ R x) → ∀ y, k ≤ G y) : Cut F e G where
  regular := U
  terminal := R
  limit := fun x => scalar_limit (error x) (small x) (estimate x)
  preserve := preserve

/-- Sufficient local alternative. A cap may have nonnegative scalar.
    For a retained point it suffices to dominate one incoming limit. -/
def Cut.of_points {X Y : Type*} {F : ℝ → X → ℝ} {e : ℝ} {G : Y → ℝ}
    (U : Set X) (R : U → ℝ)
    (limit : ∀ x : U, Tendsto (fun s => F s x) (𝓝[<] e) (𝓝 (R x)))
    (points : ∀ y, 0 ≤ G y ∨ ∃ x, R x ≤ G y) : Cut F e G where
  regular := U
  terminal := R
  limit := limit
  preserve := by
    intro k hk low y
    rcases points y with cap | ⟨x, hx⟩
    · exact hk.trans cap
    · exact (low x).trans hx

theorem left_bound {e c L : ℝ} {f : ℝ → ℝ} (hc : 0 < c) (he : 0 ≤ e)
    (limit : Tendsto f (𝓝[<] e) (𝓝 L))
    (low : ∀ᶠ s in 𝓝[<] e, -3 / (2 * (s + c)) ≤ f s) :
    -3 / (2 * (e + c)) ≤ L := by
  have cont : ContinuousAt (fun s => -3 / (2 * (s + c))) e := by
    fun_prop (disch := positivity)
  exact le_of_tendsto_of_tendsto cont.continuousWithinAt limit low

theorem Cut.transfer {X Y : Type*} {F : ℝ → X → ℝ} {e c : ℝ} {G : Y → ℝ}
    (C : Cut F e G) (hc : 0 < c) (he : 0 ≤ e)
    (low : ∀ᶠ s in 𝓝[<] e, ∀ x, -3 / (2 * (s + c)) ≤ F s x) :
    ∀ y, -3 / (2 * (e + c)) ≤ G y := by
  refine C.preserve _ (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)) fun x => ?_
  exact left_bound hc he (C.limit x) (low.mono fun _ h => h x)

variable {H : ℝ}

structure Propagation (T : Observation.{u} H)
    (F : (i : Fin (T.eventCount + 1)) → ℝ → (T.stage i).Carrier → ℝ) : Prop where
  continuous : ∀ i, ContinuousOn (fun p : ℝ × (T.stage i).Carrier => F i p.1 p.2)
    (T.interval i ×ˢ univ)
  evolve : ∀ i, ∀ t ∈ T.interval i, T.time i < t → t < H → ∀ x, AtMinimum (F i) t x
  cut : ∀ i : Fin T.eventCount,
    Nonempty (Cut (F i.castSucc) (T.time i.succ) (F i.succ (T.time i.succ)))

namespace Propagation
variable {T : Observation.{u} H}
    {F : (i : Fin (T.eventCount + 1)) → ℝ → (T.stage i).Carrier → ℝ}
    {c : ℝ} (S : Propagation T F)

theorem time_nonneg (T : Observation.{u} H) (i : Fin (T.eventCount + 1)) : 0 ≤ T.time i :=
  T.time_zero.symm.trans_le (T.time_strictMono.monotone (Fin.zero_le i))

theorem earlier {i t} (ht : t ∈ T.interval i) : Icc (T.time i) t ⊆ T.interval i :=
  fun _ hs => ⟨hs.1, hs.2.trans ht.2.1, fun j hj => hs.2.trans_lt (ht.2.2 j hj)⟩

include S

theorem interior (hc : 0 < c) {i t}
    (start : ∀ x, -3 / (2 * (T.time i + c)) ≤ F i (T.time i) x)
    (ht : t ∈ T.interval i) (hs : t < H) (x : (T.stage i).Carrier) :
    -3 / (2 * (t + c)) ≤ F i t x := by
  refine slab (F := F i) (b := t) hc (time_nonneg T i) ?_ ?_ start x ht.1
  · exact (S.continuous i).mono fun _ hp => ⟨earlier ht hp.1, hp.2⟩
  · intro s h
    exact S.evolve i s (earlier ht ⟨h.1.le, h.2⟩) h.1 (h.2.trans_lt hs)

theorem starts (hc : 0 < c) (initial : ∀ x, -3 / (2 * c) ≤ F 0 0 x) :
    ∀ i, ∀ x, -3 / (2 * (T.time i + c)) ≤ F i (T.time i) x := by
  refine Fin.induction (motive := fun i => ∀ x, -3 / (2 * (T.time i + c)) ≤ F i (T.time i) x)
    ?_ ?_
  · rwa [T.time_zero, zero_add]
  · intro i ih
    obtain ⟨C⟩ := S.cut i
    refine C.transfer hc (time_nonneg T _) ?_
    filter_upwards [T.prior i, self_mem_nhdsWithin] with s h before
    exact S.interior hc ih h (lt_of_lt_of_le before (T.bounded _))

/-- The final time need not satisfy an evolution equation. A singleton
    final slab receives its bound directly from the last cut. -/
theorem lower (hc : 0 < c) (initial : ∀ x, -3 / (2 * c) ≤ F 0 0 x)
    (i) (t) (ht : t ∈ T.interval i) (x : (T.stage i).Carrier) :
    -3 / (2 * (t + c)) ≤ F i t x := by
  have start := S.starts hc initial i
  rcases ht.1.eq_or_lt with eq | lt
  · subst t
    exact start x
  have cont : ContinuousOn (fun s => F i s x) (T.interval i) :=
    (S.continuous i).comp (continuous_id.prodMk (continuous_const (y := x))).continuousOn
      (fun _ h => ⟨h, mem_univ _⟩)
  have left : T.interval i ∈ 𝓝[<] t :=
    mem_of_superset (Ioo_mem_nhdsLT lt) (Ioo_subset_Icc_self.trans (earlier ht))
  refine left_bound hc ((time_nonneg T i).trans ht.1)
    ((cont t ht).mono_of_mem_nhdsWithin left) ?_
  filter_upwards [left, self_mem_nhdsWithin] with s h before
  exact S.interior hc start h (lt_of_lt_of_le before ht.2.1) x

end Propagation

/-- The regular set may be empty. Even then a negative output cannot
    be justified from an identically zero incoming scalar. -/
theorem excludes_drop :
    ¬ Nonempty (Cut (fun _ : ℝ => fun _ : Unit => 0) 1 (fun _ : Unit => -1)) := by
  rintro ⟨C⟩
  have h := C.preserve 0 le_rfl (fun x =>
    ge_of_tendsto (C.limit x) (Eventually.of_forall fun _ => le_rfl)) ()
  norm_num at h

/-- info: 'Poincare.Width.Scalar.Propagation.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Propagation.lower

open Lean in
run_cmd do
  for (src, dst) in [
      (``Cut.of_derivatives, ``scalar_limit),
      (``Propagation.lower, ``Propagation.starts), (``Propagation.lower, ``left_bound),
      (``Propagation.starts, ``Cut.transfer), (``Cut.transfer, ``left_bound),
      (``Propagation.starts, ``Propagation.interior), (``Propagation.interior, ``slab)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    -- Lean can factor the proof fields of a constructor into private auxiliaries.
    let mut found := body.getUsedConstantsAsSet.contains dst
    if src == ``Cut.of_derivatives then
      for aux in body.getUsedConstantsAsSet.toList do
        if let some term := (← getConstInfo aux).value? (allowOpaque := true) then
          if term.getUsedConstantsAsSet.contains dst then
            found := true
    unless found do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width.Scalar
