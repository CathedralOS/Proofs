import LineRounding

namespace Poincare.Crease.Data
open Set Topology Metric
open scoped ContDiff
open Straighten

variable (a : Data) (A : Model ≃L[ℝ] Model) (b : Model)

noncomputable def affine : Model ≃ₜ Model := A.toHomeomorph.trans (Homeomorph.addLeft b)

theorem affine_regular (x : Model) : Regular (affine A b) x := by
  change Regular (fun z ↦ b + A z) x
  refine ⟨(contDiffAt_const.add A.contDiff.contDiffAt), ?_⟩
  rw [(A.hasFDerivAt.const_add b).fderiv]
  exact A.injective

theorem detect {x : Model} (h : Regular (affine A b ∘ a.slide a.peak) x) : a.height x ≠ 0 := by
  intro he
  apply a.kink he
  have hd := h.1.differentiableAt (by simp)
  have e : a.slide a.peak = fun y ↦ A.symm ((affine A b ∘ a.slide a.peak) y - b) := by
    ext1 y
    change a.slide a.peak y = A.symm (b + A (a.slide a.peak y) - b)
    rw [add_sub_cancel_left, A.symm_apply_apply]
  have ht := hd.sub_const b
  have hu := A.symm.differentiableAt.comp x ht
  exact e.symm ▸ hu

theorem displacement (c : Model) {k η : ℝ} (hk : 0 < k) (he : 0 < η) (x : Model) :
    dist (affine A b (a.slide (a.deform c k η) x)) (affine A b (a.slide a.peak x)) ≤
      ‖A a.v‖ * η := by
  let m := a.deform c k η
  have err : |m x - a.peak x| ≤ η := (blend_bound he (weight_bound c hk x) _).2
  change dist (b + A (x + m x • a.v)) (b + A (x + a.peak x • a.v)) ≤ _
  rw [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, add_sub_add_left_eq_sub, ← sub_smul,
    map_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_left err (norm_nonneg _)

theorem away (c : Model) {k η : ℝ} (he : 0 < η) {x : Model} (hx : η < |a.height x|) :
    a.deform c k η =ᶠ[𝓝 x] a.peak := by
  filter_upwards [a.cont_height.abs.continuousAt (Ioi_mem_nhds hx)] with y hy
  have eq : rounded η (a.height y) = max (a.height y) 0 := by
    by_cases hi : a.height y ≤ 0
    · exact (rounded_neg he hi).trans (max_eq_right hi).symm
    have pos := le_of_not_ge hi
    change η < |a.height y| at hy
    rw [abs_of_nonneg pos] at hy
    exact (rounded_high he hy.le).trans (max_eq_left pos).symm
  rw [deform, blend, eq, peak]
  ring

theorem old (c : Model) {k η : ℝ} (he : 0 < η) {x : Model} (hx : η < |a.height x|)
    (h : Regular (affine A b ∘ a.slide a.peak) x) :
    Regular (affine A b ∘ a.slide (a.deform c k η)) x := by
  apply h.congr
  filter_upwards [a.away c (k := k) he hx] with y hy
  change affine A b (y + a.deform c k η y • a.v) = affine A b (y + a.peak y • a.v)
  rw [hy]

theorem inner (c : Model) {k η : ℝ} (hk : 0 < k) (he : 0 < η)
    {x : Model} (hx : dist x c < 3 * k) :
    Regular (affine A b ∘ a.slide (a.deform c k η)) x := by
  have reg := a.regular (rounded η) (rounded_smooth η) (rounded_mono he) x
  apply ((affine_regular A b _).comp reg).congr
  filter_upwards [isOpen_ball.mem_nhds (show x ∈ ball c (3 * k) from hx)] with y hy
  have eq : a.deform c k η y = rounded η (a.height y) := by
    rw [deform, blend, weight_inner hk (mem_ball.mp hy).le, sub_self, zero_mul, zero_add, one_mul]
  change affine A b (y + a.deform c k η y • a.v) = _
  rw [eq]
  rfl

end Poincare.Crease.Data

namespace Poincare.Crease.Data
open Set Topology Metric
open Straighten

/-- A replacement can be exact near C. The only points needing
rounding are on the crease, and none of these can be in C. -/
theorem localized (a : Data) (A : Model ≃L[ℝ] Model) (b : Model)
    {p : OpenPartialHomeomorph Model Model} (agree : EqOn p (affine A b ∘ a.slide a.peak) p.source)
    (c : Model) (r : ℝ) (hr : 0 < r) (hs : p.source = ball c (2 * r))
    (C : Set Model) (hc : IsCompact C) (sub : C ⊆ closedBall c r)
    (reg : ∀ x ∈ C, Regular p x) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p (p.source \ ball c r) ∧ (∀ x ∈ closedBall c r, dist (t x) (p x) < ε) ∧
      (∀ x ∈ C ∪ closedBall c (r / 2), Regular t x) ∧ (∀ x ∈ C, t =ᶠ[𝓝 x] p) := by
  have dom : closedBall c r ⊆ p.source := by rw [hs]; exact Balls.radius hr
  have prior : ∀ x ∈ C, Regular (affine A b ∘ a.slide a.peak) x := by
    intro x hx
    apply (reg x hx).congr
    filter_upwards [p.open_source.mem_nhds (dom (sub hx))] with y hy
    exact (agree hy).symm
  obtain ⟨δ, hd, clearance⟩ := Balls.margin hc a.cont_height.abs
    (fun x hx ↦ abs_pos.mpr (a.detect A b (prior x hx)))
  let k := r / 4
  have hk : 0 < k := by unfold k; positivity
  obtain ⟨u, hu, small⟩ := exists_pos_mul_lt (lt_min hk he) (max ‖a.v‖ ‖A a.v‖)
  let η := min u (δ / 2)
  have hp : 0 < η := lt_min hu (half_pos hd)
  have h₁ : ‖a.v‖ * η < k := by
    apply lt_of_le_of_lt _ (small.trans_le (min_le_left _ _))
    exact mul_le_mul (le_max_left _ _) (min_le_left _ _) hp.le
      ((norm_nonneg _).trans (le_max_left _ _))
  have h₂ : ‖A a.v‖ * η < ε := by
    apply lt_of_le_of_lt _ (small.trans_le (min_le_right _ _))
    exact mul_le_mul (le_max_right _ _) (min_le_left _ _) hp.le
      ((norm_nonneg _).trans (le_max_right _ _))
  have safe (x : Model) (hx : x ∈ C) : η < |a.height x| :=
    ((min_le_right u _).trans_lt (half_lt_self hd)).trans_le (clearance x hx)
  let e := (a.admissible c hk hp h₁).homeo.trans (affine A b)
  let t := e.toOpenPartialHomeomorph.restrOpen p.source p.open_source
  refine ⟨t, univ_inter _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have far : 4 * k ≤ dist x c := by
      have bound : r ≤ dist x c := le_of_not_gt (fun h ↦ hx.2 (mem_ball.mpr h))
      unfold k
      linarith
    have eq : a.deform c k η x = a.peak x := by
      rw [deform, blend, weight_outer hk far, sub_zero, one_mul, zero_mul, add_zero]
      rfl
    refine Eq.trans ?_ (agree hx.1).symm
    change affine A b (x + a.deform c k η x • a.v) = _
    rw [eq]
    rfl
  · intro x hx
    rw [agree (dom hx)]
    exact (a.displacement A b c hk hp x).trans_lt h₂
  · intro x hx
    rcases hx with hx|hx
    · exact a.old A b c (k := k) hp (safe x hx) (prior x hx)
    have h := mem_closedBall.mp hx
    exact a.inner A b c hk hp (by unfold k; linarith)
  · intro x hx
    filter_upwards [a.away c (k := k) hp (safe x hx),
      p.open_source.mem_nhds (dom (sub hx))] with y hy hs'
    refine Eq.trans ?_ (agree hs').symm
    change affine A b (y + a.deform c k η y • a.v) = _
    rw [hy]
    rfl

end Poincare.Crease.Data

namespace Poincare.Crease
open Set Topology Metric Filter
open Straighten

/-- An oriented equation for the plane, a transverse direction and
two invertible affine pieces agreeing on the whole plane. There is
no determinant hypothesis. -/
structure Pieces where
  L : Model →L[ℝ] ℝ
  d : ℝ
  u : Model
  normal : L u = 1
  A : Model ≃L[ℝ] Model
  B : Model ≃L[ℝ] Model
  b : Model
  c : Model
  agree : ∀ x, L x = d → b + A x = c + B x

namespace Pieces
variable (P : Pieces) {p : OpenPartialHomeomorph Model Model}

def Fits (p : OpenPartialHomeomorph Model Model) : Prop :=
  ∀ x ∈ p.source, (P.L x ≤ P.d → p x = P.b + P.A x) ∧ (P.d ≤ P.L x → p x = P.c + P.B x)

noncomputable def v := P.A.symm (P.B P.u) - P.u

theorem rank_one (x : Model) :
    P.c + P.B x = P.b + P.A (x + (P.L x - P.d) • P.v) := by
  let s := P.L x - P.d
  have hl : P.L (x - s • P.u) = P.d := by
    rw [map_sub, map_smul, P.normal, smul_eq_mul, mul_one]
    exact sub_sub_cancel _ _
  have eq := P.agree (x - s • P.u) hl
  rw [map_sub, map_smul, map_sub, map_smul] at eq
  have hv : P.A P.v = P.B P.u - P.A P.u := by
    rw [v, map_sub, P.A.apply_symm_apply]
  change P.c + P.B x = P.b + P.A (x + s • P.v)
  rw [map_add, map_smul, hv, smul_sub]
  calc
    _ = P.c + (P.B x - s • P.B P.u) + s • P.B P.u := by abel
    _ = _ := by rw [← eq]; abel

noncomputable def flip : Pieces where
  L := -P.L
  d := -P.d
  u := -P.u
  normal := by simp [P.normal]
  A := P.B
  B := P.A
  b := P.c
  c := P.b
  agree := by
    intro x hx
    exact (P.agree x (by simpa using hx)).symm

theorem flip_fits (h : P.Fits p) : P.flip.Fits p := by
  intro x hx
  obtain ⟨lo, hi⟩ := h x hx
  exact ⟨fun he ↦ hi (by simpa [flip] using he), fun he ↦ lo (by simpa [flip] using he)⟩

/-- Crossing the plane enforces a positive relative normal slope.
Otherwise a pair of nearby points from opposite sides has equal image. -/
theorem slope (h : P.Fits p) {z : Model} (hz : z ∈ p.source) (eq : P.L z = P.d) :
    0 < 1 + P.L P.v := by
  have line (w : Model) : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ p.source := by
    have cv : Continuous (fun t : ℝ ↦ z + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have mem := cv.continuousAt (x := 0)
      (p.open_source.mem_nhds (by simpa using hz))
    exact nhdsWithin_le_nhds mem
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hx, hy⟩ := (pos.and
    ((line P.u).and (line (P.u + P.v)))).exists
  change 0 < t at ht
  by_contra! bad
  have high : P.L (z + t • P.u) = P.d + t := by
    rw [map_add, eq, map_smul, P.normal, smul_eq_mul, mul_one]
  have low : P.L (z + t • (P.u + P.v)) ≤ P.d := by
    rw [map_add, eq, map_smul, smul_eq_mul, map_add, P.normal]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le bad)
  have same : p (z + t • P.u) = p (z + t • (P.u + P.v)) := by
    rw [(h _ hx).2 (by rw [high]; exact le_add_of_nonneg_right ht.le),
      (h _ hy).1 low, P.rank_one, high, add_sub_cancel_left, smul_add, add_assoc]
  have hv := add_left_cancel (p.injOn hx hy same)
  have zero : P.v = 0 :=
    add_left_cancel ((smul_right_injective Model ht.ne' hv).symm.trans (add_zero P.u).symm)
  rw [zero, map_zero, add_zero] at bad
  exact one_pos.not_ge bad

/-- Reversing the two pieces takes the reciprocal normal slope. -/
theorem reciprocal : (1 + P.L P.v) * (1 + P.flip.L P.flip.v) = 1 := by
  let x := P.B.symm (P.A P.u)
  have base := P.rank_one 0
  have step := P.rank_one x
  rw [map_zero, map_zero, add_zero, zero_sub, zero_add] at base
  rw [show P.B x = P.A P.u from P.B.apply_symm_apply _, base] at step
  have eq : P.u = x + P.L x • P.v := by
    apply P.A.injective
    rw [map_add, map_smul, map_smul] at step
    rw [map_add, map_smul]
    rw [sub_smul, neg_smul] at step
    have clean := add_left_cancel (show P.b + (-(P.d • P.A P.v) + P.A P.u) =
        P.b + (P.A x + (P.L x • P.A P.v - P.d • P.A P.v)) by
      rw [← add_assoc]; exact step)
    calc
      _ = -P.d • P.A P.v + P.A P.u + P.d • P.A P.v := by rw [neg_smul]; abel
      _ = _ := by rw [neg_smul, clean]; abel
  have one : 1 = P.L x + P.L x * P.L P.v := by
    have he := congrArg P.L eq
    rw [P.normal, map_add, map_smul, smul_eq_mul] at he
    exact he
  have changeSide : P.flip.v = P.u - x := by
    change P.B.symm (P.A (-P.u)) - -P.u = P.u - x
    rw [map_neg, map_neg, sub_neg_eq_add, add_comm, sub_eq_add_neg]
  rw [changeSide, show P.flip.L = -P.L from rfl, neg_apply,
    map_sub, P.normal]
  nlinarith

end Pieces
end Poincare.Crease
