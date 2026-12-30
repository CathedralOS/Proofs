import SingleBall

namespace Poincare.Crease
open Set Metric Topology

/-- The two linear pieces differ by a rank-one map. The direction v
may be tangential or have an outward normal component. -/
structure Data where
  L : Model →L[ℝ] ℝ
  d : ℝ
  v : Model
  outward : 0 ≤ L v
  transverse : ∃ u, L u = 1
  active : v ≠ 0

namespace Data
variable (a : Data)

noncomputable def height (x : Model) : ℝ := a.L x - a.d
noncomputable def peak (x : Model) := max (a.height x) 0
noncomputable def slide (m : Model → ℝ) (x : Model) := x + m x • a.v

theorem cont_height : Continuous a.height := a.L.continuous.sub continuous_const
theorem cont_peak : Continuous a.peak := a.cont_height.max continuous_const

theorem advance (x : Model) {t : ℝ} (ht : 0 ≤ t) :
    a.height x ≤ a.height (x + t • a.v) := by
  rw [height, height, map_add, map_smul, smul_eq_mul]
  exact sub_le_sub (le_add_of_nonneg_right (mul_nonneg ht a.outward)) le_rfl

structure Admissible (m : Model → ℝ) : Prop where
  cont : Continuous m
  bound : ∀ x, m x ∈ Icc 0 (a.peak x)
  rise : ∀ x t, 0 < t → m x < t + m (x + t • a.v)

theorem original : a.Admissible a.peak where
  cont := a.cont_peak
  bound := fun _ ↦ ⟨le_max_right _ _, le_rfl⟩
  rise x _ ht :=
    (max_le_max (a.advance x ht.le) (le_refl (0 : ℝ))).trans_lt (lt_add_of_pos_left _ ht)

namespace Admissible
variable {a : Data} {m : Model → ℝ} (h : a.Admissible m)
include h

theorem continuous : Continuous (a.slide m) := continuous_id.add (h.cont.smul continuous_const)

theorem ordered {x y : Model} (same : a.slide m x = a.slide m y) : m x ≤ m y := by
  by_contra! lt
  have eq : x + (m x - m y) • a.v = y := by
    rw [sub_smul, ← add_sub_assoc, sub_eq_iff_eq_add]
    exact same
  have wrong := h.rise x _ (sub_pos.mpr lt)
  rw [eq, sub_add_cancel] at wrong
  exact wrong.false

theorem inj : Function.Injective (a.slide m) := by
  intro x y same
  have eq := le_antisymm (h.ordered same) (h.ordered same.symm)
  change x + m x • a.v = y + m y • a.v at same
  rw [eq] at same
  exact add_right_cancel same

/-- Solve on the line through y parallel to the displacement.
The normal bound puts a root between 0 and peak y. -/
theorem onto : Function.Surjective (a.slide m) := by
  intro y
  let f := fun t : ℝ ↦ t - m (y - t • a.v)
  have cf : Continuous f :=
    continuous_id.sub (h.cont.comp (continuous_const.sub (continuous_id.smul continuous_const)))
  have le : f 0 ≤ 0 := by simpa [f] using (h.bound y).1
  have hi : 0 ≤ f (a.peak y) := by
    let t := a.peak y
    have adv := a.advance (y - t • a.v) (show 0 ≤ t from (h.bound y).1.trans (h.bound y).2)
    rw [sub_add_cancel] at adv
    exact sub_nonneg.mpr ((h.bound _).2.trans (max_le_max adv le_rfl))
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 (a.peak y) cf (show (0 : ℝ) ∈ Icc _ _ from ⟨le, hi⟩)
  have eq : t = m (y - t • a.v) := sub_eq_zero.mp ht
  refine ⟨y - t • a.v, ?_⟩
  rw [slide, ← eq, sub_add_cancel]

/-- Every preimage of a compact K lies in a compact set of line
segments ending at points of K. -/
theorem proper : IsProperMap (a.slide m) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨h.continuous, ?_⟩
  intro K hk
  by_cases ne : K.Nonempty
  · obtain ⟨y, _, top⟩ := hk.exists_isMaxOn ne a.cont_peak.continuousOn
    let back := fun q : Model × ℝ ↦ q.1 - q.2 • a.v
    have cb : Continuous back :=
      continuous_fst.sub (continuous_snd.smul continuous_const)
    have hc := (hk.prod (isCompact_Icc (a := (0 : ℝ)) (b := a.peak y))).image cb
    apply hc.of_isClosed_subset (hk.isClosed.preimage h.continuous)
    intro x hx
    have le : a.peak x ≤ a.peak (a.slide m x) := max_le_max (a.advance x (h.bound x).1) le_rfl
    have up : m x ≤ a.peak y := (h.bound x).2.trans (le.trans (top hx))
    refine ⟨(a.slide m x, m x), ⟨hx, (h.bound x).1, up⟩, ?_⟩
    exact add_sub_cancel_right _ _
  rw [not_nonempty_iff_eq_empty.mp ne, preimage_empty]
  exact isCompact_empty

noncomputable def homeo (h : a.Admissible m) : Model ≃ₜ Model :=
  (Equiv.ofBijective (a.slide m) ⟨h.inj, h.onto⟩).toHomeomorphOfContinuousClosed
    h.continuous h.proper.isClosedMap

end Admissible
end Data
end Poincare.Crease

namespace Poincare.Crease
open Set Metric Real
open scoped ContDiff

noncomputable def rounded (η s : ℝ) := s * smoothTransition (s / η)

variable {η k : ℝ}

theorem rounded_smooth (η : ℝ) : ContDiff ℝ ∞ (rounded η) :=
  contDiff_id.mul (smoothTransition.contDiff.comp (contDiff_id.div_const η))

theorem rounded_neg (he : 0 < η) {s : ℝ} (hs : s ≤ 0) : rounded η s = 0 := by
  rw [rounded, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hs he.le), mul_zero]

theorem rounded_high (he : 0 < η) {s : ℝ} (hs : η ≤ s) : rounded η s = s := by
  rw [rounded, smoothTransition.one_of_one_le ((one_le_div he).mpr hs), mul_one]

theorem rounded_bound (he : 0 < η) (s : ℝ) :
    rounded η s ∈ Icc 0 (max s 0) ∧ max s 0 - rounded η s ≤ η := by
  by_cases h : s ≤ 0
  · rw [rounded_neg he h, max_eq_right h, sub_self]
    exact ⟨⟨le_rfl, le_rfl⟩, he.le⟩
  have hn := le_of_not_ge h
  rw [max_eq_left hn]
  have pos : 0 ≤ rounded η s := mul_nonneg hn (smoothTransition.nonneg _)
  refine ⟨⟨pos, mul_le_of_le_one_right hn (smoothTransition.le_one _)⟩, ?_⟩
  by_cases hi : η ≤ s
  · rw [rounded_high he hi, sub_self]
    exact he.le
  exact (sub_le_self s pos).trans (le_of_not_ge hi)

theorem rounded_mono (he : 0 < η) : Monotone (rounded η) := by
  intro s t h
  by_cases hs : s ≤ 0
  · rw [rounded_neg he hs]
    exact (rounded_bound he t).1.1
  exact mul_le_mul h (smoothTransition.monotone (div_le_div_of_nonneg_right h he.le))
    (smoothTransition.nonneg _) ((le_of_not_ge hs).trans h)

noncomputable def cutoff (c : Model) (k : ℝ) (x : Model) := min k (max 0 (4 * k - dist x c))
noncomputable def weight (c : Model) (k : ℝ) (x : Model) := cutoff c k x / k

theorem cutoff_lip (c : Model) (k : ℝ) : LipschitzWith 1 (cutoff c k) := by
  have h : LipschitzWith 1 (fun x ↦ 4 * k - dist x c) := by
    apply LipschitzWith.mk_one
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm]
    exact abs_dist_sub_le x y c
  exact (h.const_max 0).const_min k

theorem weight_bound (c : Model) (hk : 0 < k) (x : Model) : weight c k x ∈ Icc 0 1 :=
  ⟨div_nonneg (le_min hk.le (le_max_left _ _)) hk.le, (div_le_one hk).mpr (min_le_left _ _)⟩

theorem weight_inner {c x : Model} (hk : 0 < k) (h : dist x c ≤ 3 * k) : weight c k x = 1 := by
  rw [weight, cutoff, min_eq_left (le_max_of_le_right (by linarith : k ≤ 4 * k - dist x c)),
    div_self hk.ne']

theorem weight_outer {c x : Model} (hk : 0 < k) (h : 4 * k ≤ dist x c) : weight c k x = 0 := by
  rw [weight, cutoff, max_eq_left (sub_nonpos.mpr h), min_eq_right hk.le, zero_div]

noncomputable def blend (η u s : ℝ) := (1 - u) * max s 0 + u * rounded η s

theorem blend_bound (he : 0 < η) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    blend η u s ∈ Icc 0 (max s 0) ∧ |blend η u s - max s 0| ≤ η := by
  obtain ⟨⟨pos, le⟩, err⟩ := rounded_bound he s
  have diff : max s 0 - blend η u s = u * (max s 0 - rounded η s) := by unfold blend; ring
  have hi : blend η u s ≤ max s 0 :=
    sub_nonneg.mp (diff.symm ▸ mul_nonneg hu.1 (sub_nonneg.mpr le))
  refine ⟨⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) (le_max_right _ _))
    (mul_nonneg hu.1 pos), hi⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi), diff]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr le) hu.2).trans err

theorem blend_mono (he : 0 < η) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Monotone (blend η u) :=
  fun _ _ h ↦ add_le_add (mul_le_mul_of_nonneg_left (max_le_max h le_rfl) (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (rounded_mono he h) hu.1)

theorem vary (he : 0 < η) (u v s : ℝ) :
    blend η u s - blend η v s ≤ |v - u| * η := by
  obtain ⟨⟨_, le⟩, err⟩ := rounded_bound he s
  calc
    _ = (v - u) * (max s 0 - rounded η s) := by unfold blend; ring
    _ ≤ _ := mul_le_mul (le_abs_self _) err (sub_nonneg.mpr le) (abs_nonneg _)

namespace Data
variable (a : Data) (c : Model)

noncomputable def deform (k η : ℝ) (x : Model) :=
  blend η (weight c k x) (a.height x)

theorem admissible (hk : 0 < k) (he : 0 < η) (small : ‖a.v‖ * η < k) :
    a.Admissible (a.deform c k η) := by
  have cw : Continuous (weight c k) := (cutoff_lip c k).continuous.div_const k
  refine ⟨((continuous_const.sub cw).mul a.cont_peak).add
    (cw.mul ((rounded_smooth η).continuous.comp a.cont_height)),
    fun x ↦ (blend_bound he (weight_bound c hk x) _).1, ?_⟩
  intro x t ht
  let y := x + t • a.v
  have hxy : dist y x = t * ‖a.v‖ := by
    rw [dist_eq_norm, show y - x = t • a.v from add_sub_cancel_left _ _, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
  have hw : |weight c k y - weight c k x| ≤ (t * ‖a.v‖) / k := by
    rw [weight, weight, ← sub_div, abs_div, abs_of_pos hk]
    have le := (cutoff_lip c k).dist_le_mul y x
    rw [Real.dist_eq, hxy, NNReal.coe_one, one_mul] at le
    exact div_le_div_of_nonneg_right le hk.le
  have inc := blend_mono he (weight_bound c hk y) (a.advance x ht.le)
  have err := vary he (weight c k x) (weight c k y) (a.height x)
  have budget : t * ‖a.v‖ / k * η < t := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hk, mul_assoc]
    exact mul_lt_mul_of_pos_left small ht
  apply sub_lt_iff_lt_add.mp
  exact (sub_le_sub le_rfl inc).trans_lt
    (err.trans_lt ((mul_le_mul_of_nonneg_right hw he.le).trans_lt budget))

end Data
end Poincare.Crease

namespace Poincare.Crease.Data
open Set Metric Topology
open scoped ContDiff
open Straighten
variable (a : Data)

/-- A monotone smooth cross-section has nonsingular derivative because
its possible extra eigenvalue is 1 + m' · L v, at least one. -/
theorem regular (m : ℝ → ℝ) (smooth : ContDiff ℝ ∞ m) (mono : Monotone m) (x : Model) :
    Regular (a.slide (m ∘ a.height)) x := by
  have hh : ContDiff ℝ ∞ a.height := a.L.contDiff.sub contDiff_const
  refine ⟨(contDiff_id.add ((smooth.comp hh).smul contDiff_const)).contDiffAt, ?_⟩
  have dm := (smooth.differentiable (by simp) (a.height x)).hasDerivAt
  have dh : HasFDerivAt a.height a.L x := (a.L.hasFDerivAt.sub_const a.d)
  have ds := dm.comp_hasFDerivAt_of_eq x dh rfl
  have df := ((hasFDerivAt_id (𝕜 := ℝ) x).add (ds.smul_const a.v)).fderiv
  intro y z eq
  let u := y - z
  have zero : fderiv ℝ (a.slide (m ∘ a.height)) x u = 0 := by
    rw [show u = y - z from rfl, map_sub, eq, sub_self]
  have kernel : u + (deriv m (a.height x) * a.L u) • a.v = 0 := by
    exact (DFunLike.congr_fun df u).symm.trans zero
  have hl := congrArg a.L kernel
  rw [map_add, map_smul, smul_eq_mul, map_zero] at hl
  have fact : (1 + deriv m (a.height x) * a.L a.v) * a.L u = 0 := by
    rw [add_mul, one_mul, mul_right_comm]
    exact hl
  have pos := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mono.deriv_nonneg (x := a.height x)) a.outward)
  have van := (mul_eq_zero.mp fact).resolve_left pos.ne'
  rw [van, mul_zero, zero_smul, add_zero] at kernel
  exact sub_eq_zero.mp kernel

/-- At each point of the separating plane, the two one-sided derivatives
along a single transverse line differ by v. -/
theorem kink {x : Model} (hx : a.height x = 0) :
    ¬ DifferentiableAt ℝ (a.slide a.peak) x := by
  obtain ⟨u, hu⟩ := a.transverse
  let l : ℝ → Model := fun t ↦ x + t • u
  have hl : HasDerivAt l u 0 := by
    simpa only [one_smul, id_eq] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x)
  have hz : l 0 = x := by simp [l]
  have eq (t : ℝ) : a.height (l t) = t := by
    unfold height l
    rw [map_add, map_smul, hu, smul_eq_mul, mul_one]
    unfold height at hx
    linarith
  let f := a.slide a.peak ∘ l
  have left : HasDerivWithinAt f u (Iic 0) 0 := by
    apply hl.hasDerivWithinAt.congr_of_mem _ self_mem_Iic
    intro t ht
    change l t + max (a.height (l t)) 0 • a.v = l t
    rw [eq t, max_eq_right ht, zero_smul, add_zero]
  have right : HasDerivWithinAt f (u + a.v) (Ici 0) 0 := by
    have line : HasDerivAt (fun t : ℝ ↦ t • a.v) a.v 0 := by
      simpa only [one_smul, id_eq] using (hasDerivAt_id (0 : ℝ)).smul_const a.v
    apply (hl.add line).hasDerivWithinAt.congr_of_mem _ self_mem_Ici
    intro t ht
    change l t + max (a.height (l t)) 0 • a.v = l t + t • a.v
    rw [eq t, max_eq_left ht]
  intro dif
  have dh : DifferentiableAt ℝ (a.slide a.peak) (l 0) := hz.symm ▸ dif
  have hf : DifferentiableAt ℝ f 0 := dh.comp 0 hl.differentiableAt
  have li := uniqueDiffOn_Iic 0 0 self_mem_Iic
  have ri := uniqueDiffOn_Ici 0 0 self_mem_Ici
  have el := (left.derivWithin li).symm.trans (hf.derivWithin li)
  have er := (right.derivWithin ri).symm.trans (hf.derivWithin ri)
  exact a.active (add_left_cancel ((er.trans el.symm).trans (add_zero u).symm))

/-- The plane contains a line through each of its points, including
when v itself has a normal component. -/
theorem seam_line {x u : Model} (hx : a.height x = 0) (hu : a.L u = 0) (t : ℝ) :
    ¬ DifferentiableAt ℝ (a.slide a.peak) (x + t • u) := by
  apply a.kink
  rw [height, map_add, map_smul, hu, smul_zero, add_zero]
  exact hx

theorem nondiscrete (x : Model) (hx : a.height x = 0) (ε : ℝ) (he : 0 < ε) :
    ∃ y ∈ ball x ε, y ≠ x ∧ ¬DifferentiableAt ℝ (a.slide a.peak) y := by
  have bad : ¬Function.Injective a.L := by
    intro hinj
    have dim := LinearMap.finrank_le_finrank_of_injective (f := a.L.toLinearMap) hinj
    norm_num [Model, finrank_euclideanSpace_fin] at dim
  obtain ⟨p, q, eq, ne⟩ := Function.not_injective_iff.mp bad
  let u := p - q
  have hu : a.L u = 0 := by rw [show u = p - q from rfl, map_sub, eq, sub_self]
  obtain ⟨t, ht, small⟩ := exists_pos_mul_lt he ‖u‖
  refine ⟨x + t • u, ?_, ?_, a.seam_line hx hu t⟩
  · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, mul_comm]
    exact small
  intro hy
  have hv : t • u = 0 := add_left_cancel (hy.trans (add_zero x).symm)
  exact (smul_ne_zero ht.ne' (sub_ne_zero.mpr ne)) hv

end Poincare.Crease.Data
