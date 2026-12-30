import RadialProfile

namespace Poincare.Singular
open Set Topology Metric Filter
open scoped ContDiff Manifold
open Straighten

variable {p : OpenPartialHomeomorph Model Model} {z : Model}

/-- Local coordinates for a radial singularity. The input coordinate
is a homeomorphism regular near z. The output function only has to be
regular along the images of nearby points. -/
structure Chart (p : OpenPartialHomeomorph Model Model) (z : Model) where
  w : ℝ → ℝ
  profile : Profile w
  vanishes : w 0 = 0
  g : Model ≃ₜ Model
  k : Model → Model
  center : g z = 0
  match_near : ∀ᶠ x in 𝓝 z, p x = k (radial w (g x)) ∧
    Regular g x ∧ Regular k (radial w (g x))

namespace Chart
variable (a : Chart p z)

/-- Conjugate the replacement by the chart. -/
noncomputable def change (η : ℝ) (he : 0 < η) : Model ≃ₜ Model :=
  ((a.g.trans (a.profile.lifted he).homeo).trans a.profile.homeo.symm).trans a.g.symm

theorem transformed (η : ℝ) (he : 0 < η) (x : Model) :
    radial a.w (a.g (a.change η he x)) = radial (a.w ∘ liftRadius η) (a.g x) := by
  change a.profile.homeo (a.g (a.g.symm (a.profile.homeo.symm
    ((a.profile.lifted he).homeo (a.g x))))) = _
  rw [a.g.apply_symm_apply, a.profile.homeo.apply_symm_apply]
  rfl

theorem fixed (η : ℝ) (he : 0 < η) {x : Model} (hx : 2 * η ≤ ‖a.g x‖ ^ 2) :
    a.change η he x = x := by
  apply a.g.injective
  apply a.profile.inj
  rw [a.transformed, radial, Function.comp_apply, lift_high he hx]
  rfl

include a in
theorem singular : fderiv ℝ p z = 0 := by
  obtain ⟨_, rg, rk⟩ := a.match_near.self_of_nhds
  have eq : p =ᶠ[𝓝 z] a.k ∘ (radial a.w ∘ a.g) :=
    a.match_near.mono fun _ hx ↦ hx.1
  have hd := a.profile.smooth_radial.differentiable (by simp) (a.g z)
  have hg := rg.1.differentiableAt (by simp)
  have hk := rk.1.differentiableAt (by simp)
  rw [eq.fderiv_eq, fderiv_comp z hk (hd.comp z hg), fderiv_comp z hd hg,
    a.center, a.profile.critical a.vanishes]
  ext1 v
  simp

/-- Shrink the support until both the old and new values stay within
ε/2 of the center value. Outside the support even the germs agree. -/
theorem repair (hz : z ∈ p.source) {U : Set Model} (hu : U ∈ 𝓝 z)
    (ε : ℝ) (he : 0 < ε) (a : Chart p z) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      (∀ x ∉ U, t =ᶠ[𝓝 x] p) ∧ (∀ x, dist (t x) (p x) < ε) ∧
      ∀ x, x = z ∨ Regular p x → Regular t x := by
  let N := {x | p x = a.k (radial a.w (a.g x)) ∧ Regular a.g x ∧
    Regular a.k (radial a.w (a.g x)) ∧ x ∈ p.source ∧ x ∈ U ∧ dist (p x) (p z) < ε / 2}
  have n : N ∈ 𝓝 z := by
    filter_upwards [a.match_near, p.open_source.mem_nhds hz, hu,
      p.continuousAt hz (ball_mem_nhds (p z) (half_pos he))] with x hx hs hU hd
    exact ⟨hx.1, hx.2.1, hx.2.2, hs, hU, hd⟩
  have n' : a.g.symm ⁻¹' N ∈ 𝓝 (0 : Model) := by
    rw [← a.center]
    exact (a.g.symm.continuous.continuousAt (x := a.g z))
      (show N ∈ 𝓝 (a.g.symm (a.g z)) by rw [a.g.symm_apply_apply]; exact n)
  obtain ⟨δ, hd, inc⟩ := Metric.mem_nhds_iff.mp n'
  let η := (δ / 2) ^ 2 / 2
  have hp : 0 < η := half_pos (pow_pos (half_pos hd) 2)
  let T := a.change η hp
  let V := {x | ‖a.g x‖ < δ}
  have sub : V ⊆ N := by
    intro x hx
    have h : a.g.symm (a.g x) ∈ N := inc (by rw [mem_ball, dist_zero_right]; exact hx)
    rw [a.g.symm_apply_apply] at h
    exact h
  have zo : z ∈ V := by change ‖a.g z‖ < δ; rw [a.center, norm_zero]; exact hd
  have stay (x : Model) (hx : x ∉ V) : T x = x := by
    apply a.fixed
    rw [show 2 * η = (δ / 2) ^ 2 by unfold η; rw [two_mul, add_halves]]
    exact pow_le_pow_left₀ (half_pos hd).le ((half_lt_self hd).le.trans (le_of_not_gt hx)) 2
  have maps : MapsTo T V V := by
    intro x hx
    by_contra hy
    have ex : T x = x := T.injective (stay _ hy)
    exact hy (ex.symm ▸ hx)
  let t := T.toOpenPartialHomeomorph ≫ₕ p
  have hs : t.source = p.source := by
    ext x
    change (x ∈ univ ∧ T x ∈ p.source) ↔ x ∈ p.source
    by_cases hx : x ∈ V
    · exact ⟨fun _ ↦ (sub hx).2.2.2.1,
        fun _ ↦ ⟨trivial, (sub (maps hx)).2.2.2.1⟩⟩
    rw [stay x hx]
    exact and_iff_right trivial
  have ident {x : Model} (hx : x ∉ V) : t x = p x := congrArg p (stay x hx)
  have local_id {x : Model} (hx : x ∉ V) : t =ᶠ[𝓝 x] p := by
    have high : δ / 2 < ‖a.g x‖ := (half_lt_self hd).trans_le (le_of_not_gt hx)
    filter_upwards [(a.g.continuous.norm.continuousAt (x := x)) (Ioi_mem_nhds high)] with y hy
    change p (a.change η hp y) = p y
    apply congrArg p
    apply a.fixed
    rw [show 2 * η = (δ / 2) ^ 2 by unfold η; rw [two_mul, add_halves]]
    exact pow_le_pow_left₀ (half_pos hd).le (le_of_lt hy) 2
  refine ⟨t, hs, fun _ hx ↦ local_id (fun hv ↦ hx (sub hv).2.2.2.2.1), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ V
    · have h₁ := (sub (maps hx)).2.2.2.2.2
      have h₂ := (sub hx).2.2.2.2.2
      change dist (p (T x)) (p x) < ε
      exact (dist_triangle_right _ _ (p z)).trans_lt
        ((add_lt_add h₁ h₂).trans_eq (add_halves ε))
    rw [ident hx, dist_self]
    exact he
  · intro x hx
    by_cases h : x ∈ V
    · have hg := (sub h).2.1
      have hk := (sub (maps h)).2.2.1
      rw [show radial a.w (a.g (T x)) = _ from a.transformed η hp x] at hk
      apply ((hk.comp (a.profile.regular_lift hp (a.g x))).comp hg).congr
      have hv : IsOpen V := isOpen_lt a.g.continuous.norm continuous_const
      filter_upwards [hv.mem_nhds h] with y hy
      change p (T y) = a.k (radial (a.w ∘ liftRadius η) (a.g y))
      rw [(sub (maps hy)).1, show radial a.w (a.g (T y)) = _ from a.transformed η hp y]
    have hr := hx.resolve_left fun eq ↦ h (eq.symm ▸ zo)
    exact hr.congr (local_id h)

end Chart
end Poincare.Singular

namespace Poincare.Singular
open Set Topology Metric
open Straighten
open scoped ContDiff Manifold

variable {p : OpenPartialHomeomorph Model Model} {z : Model}

/-- A genuine failure of the inverse smoothness criterion. -/
theorem Chart.blocked (a : Chart p z) (hz : z ∈ p.source) :
    ¬DifferentiableAt ℝ p.symm (p z) := by
  intro inv
  obtain ⟨_, rg, rk⟩ := a.match_near.self_of_nhds
  have same : p =ᶠ[𝓝 z] a.k ∘ (radial a.w ∘ a.g) :=
    a.match_near.mono fun _ hx ↦ hx.1
  have hd := a.profile.smooth_radial.differentiable (by simp) (a.g z)
  have hg := rg.1.differentiableAt (by simp)
  have hk := rk.1.differentiableAt (by simp)
  have hp : DifferentiableAt ℝ p z := (hk.comp z (hd.comp z hg)).congr_of_eventuallyEq same
  have h : (p.symm ∘ p) =ᶠ[𝓝 z] id :=
    Filter.eventually_of_mem (p.open_source.mem_nhds hz) (fun _ hx ↦ p.left_inv hx)
  have eq := h.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp z inv hp, a.singular, fderiv_id] at eq
  obtain ⟨v, hv⟩ := exists_ne (0 : Model)
  exact hv (by simpa using (DFunLike.congr_fun eq v).symm)

/-- The local model only depends on the germ. -/
noncomputable def Chart.congr (a : Chart p z) {t : OpenPartialHomeomorph Model Model}
    (eq : t =ᶠ[𝓝 z] p) : Chart t z where
  w := a.w
  profile := a.profile
  vanishes := a.vanishes
  g := a.g
  k := a.k
  center := a.center
  match_near := by
    filter_upwards [a.match_near, eq] with y h e
    exact ⟨e.trans h.1, h.2⟩

/-- Fix one point while leaving neighborhoods of the remaining points
untouched, then run the induction with half the displacement budget. -/
theorem finite {U D : Set Model} (ho : IsOpen U)
    (s : Finset Model) (hs : ∀ z ∈ s, z ∈ U ∩ p.source)
    (charts : ∀ z ∈ s, Nonempty (Chart p z))
    (old : ∀ x ∈ D, x ∉ s → Regular p x) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p Uᶜ ∧ (∀ x, dist (t x) (p x) < ε) ∧ ∀ x ∈ D, Regular t x := by
  classical
  induction s using Finset.induction_on generalizing p ε with
  | empty =>
    exact ⟨p, rfl, fun _ _ ↦ rfl, fun x ↦ by rw [dist_self]; exact he,
      fun x hx ↦ old x hx (Finset.notMem_empty _)⟩
  | insert z s hz ih =>
    obtain ⟨hu, hsrc⟩ := hs z (Finset.mem_insert_self _ _)
    obtain ⟨a⟩ := charts z (Finset.mem_insert_self _ _)
    let V := U \ (s : Set Model)
    have hv : V ∈ 𝓝 z := (ho.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hu, hz⟩
    obtain ⟨q, hq, fixed, close, good⟩ := a.repair hsrc hv _ (half_pos he)
    have sub : ∀ y ∈ s, y ∈ U ∩ q.source := by
      rw [hq]
      exact fun y hy ↦ hs y (Finset.mem_insert_of_mem hy)
    have cs : ∀ y ∈ s, Nonempty (Chart q y) := by
      intro y hy
      obtain ⟨b⟩ := charts y (Finset.mem_insert_of_mem hy)
      exact ⟨b.congr (fixed y fun h ↦ h.2 hy)⟩
    have new : ∀ x ∈ D, x ∉ s → Regular q x := by
      intro x hx out
      apply good
      by_cases eq : x = z
      · exact Or.inl eq
      exact Or.inr (old x hx (by simpa only [Finset.mem_insert, not_or] using And.intro eq out))
    obtain ⟨t, ht, unchanged, small, reg⟩ := ih sub cs new _ (half_pos he)
    refine ⟨t, ht.trans hq, ?_, ?_, reg⟩
    · intro x hx
      exact (unchanged hx).trans (fixed x (fun h ↦ hx h.1)).self_of_nhds
    intro x
    exact (dist_triangle _ (q x) _).trans_lt
      ((add_lt_add (small x) (close x)).trans_eq (add_halves ε))

/-- Specialize to the exact requested output of Balls.Relative. -/
theorem one_ball (c : Model) (r : ℝ) (hr : 0 < r) (hs : p.source = ball c (2 * r))
    (C : Set Model) (reg : ∀ x ∈ C, Regular p x)
    (s : Finset Model) (inside : ∀ z ∈ s, z ∈ closedBall c (r / 2))
    (charts : ∀ z ∈ s, Nonempty (Chart p z))
    (old : ∀ x ∈ closedBall c (r / 2), x ∉ s → Regular p x) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p (p.source \ ball c r) ∧ (∀ x ∈ closedBall c r, dist (t x) (p x) < ε) ∧
      ∀ x ∈ C ∪ closedBall c (r / 2), Regular t x := by
  have sub : ∀ z ∈ s, z ∈ ball c r ∩ p.source := by
    intro z hz
    rw [hs]
    exact ⟨closedBall_subset_ball (half_lt_self hr) (inside z hz),
      Balls.radius hr (Balls.inner hr (inside z hz))⟩
  have key : ∀ x ∈ C ∪ closedBall c (r / 2), x ∉ s → Regular p x :=
    fun x hx out ↦ hx.elim (reg x) (fun h ↦ old x h out)
  obtain ⟨t, same, fix, near, good⟩ := finite isOpen_ball s sub charts key ε he
  exact ⟨t, same, fun _ h ↦ fix h.2, fun x _ ↦ near x, good⟩

end Poincare.Singular

namespace Poincare.Singular
open Set Metric Topology
open scoped ContDiff Manifold
open Straighten

theorem power_profile (n : ℕ) : Profile (fun s : ℝ ↦ s ^ (n + 1)) :=
  ⟨contDiff_id.pow _, fun _ hx _ _ h ↦ pow_le_pow_left₀ hx h _, by simp,
    fun _ h ↦ pow_pos h _⟩

/-- At n = 0 this is the radial cubic. Higher n give each odd order
2n + 3. The domain is the doubled ball at radius r = 1/4. -/
noncomputable def exampleMap (n : ℕ) : OpenPartialHomeomorph Model Model :=
  (power_profile n).homeo.toOpenPartialHomeomorph.restrOpen (ball 0 (2 * (1 / 4))) isOpen_ball

theorem example_source (n : ℕ) : (exampleMap n).source = ball 0 (2 * (1 / 4)) :=
  univ_inter _

theorem example_target (n : ℕ) : (exampleMap n).target ⊆ ball 0 1 := by
  intro y hy
  let p := exampleMap n
  let x := p.symm y
  have hx : x ∈ (exampleMap n).source := p.map_target hy
  rw [example_source, mem_ball, dist_zero_right] at hx
  have h1 : ‖x‖ < 1 := hx.trans (by norm_num)
  have h2 : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) h1.le
  have h3 := pow_le_one₀ (sq_nonneg ‖x‖) h2 (n := n + 1)
  have hm : p x ∈ ball (0 : Model) 1 := by
    rw [mem_ball, dist_zero_right]
    change ‖radial (fun s : ℝ ↦ s ^ (n + 1)) x‖ < 1
    rw [(power_profile n).norm_radial]
    exact (mul_le_of_le_one_left (norm_nonneg _) h3).trans_lt h1
  exact (show p x = y from p.right_inv hy) ▸ hm

noncomputable def example_chart (n : ℕ) : Chart (exampleMap n) 0 where
  w := fun s ↦ s ^ (n + 1)
  profile := power_profile n
  vanishes := by simp
  g := Homeomorph.refl _
  k := id
  center := rfl
  match_near := by
    have rid (x : Model) : Regular id x := by
      refine ⟨contDiffAt_id, ?_⟩
      rw [fderiv_id]
      exact Function.injective_id
    exact Filter.Eventually.of_forall fun _ ↦ ⟨rfl, rid _, rid _⟩

theorem example_fails (n : ℕ) :
    fderiv ℝ (exampleMap n) 0 = 0 ∧
    ¬DifferentiableAt ℝ (exampleMap n).symm (exampleMap n 0) :=
  ⟨(example_chart n).singular, (example_chart n).blocked (by
    rw [example_source]; exact mem_ball_self (by norm_num))⟩

theorem example_repaired (n : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = (exampleMap n).source ∧
      EqOn t (exampleMap n) ((exampleMap n).source \ ball 0 (1 / 4)) ∧
      (∀ x ∈ closedBall 0 (1 / 4), dist (t x) (exampleMap n x) < ε) ∧
      ∀ x ∈ closedBall 0 (1 / 4 / 2), Regular t x := by
  have h : ∀ x ∈ closedBall (0 : Model) (1 / 4 / 2), x ∉ ({0} : Finset Model) →
      Regular (exampleMap n) x := by
    intro x _ out
    have hx : x ≠ 0 := by simpa using out
    exact (power_profile n).regular x (pow_pos (pow_pos (norm_pos_iff.mpr hx) 2) _)
  obtain ⟨t, ht, fixed, close, good⟩ := one_ball 0 (1 / 4) (by norm_num) (example_source n)
    ∅ (fun _ hx ↦ hx.elim) {0} (by
      intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact mem_closedBall_self (by norm_num))
    (by
      intro z hz
      obtain rfl := Finset.mem_singleton.mp hz
      exact ⟨example_chart n⟩) h ε he
  exact ⟨t, ht, fixed, close, fun x hx ↦ good x (Or.inr hx)⟩

end Poincare.Singular

namespace Poincare.Singular

/-- info: 'Poincare.Singular.one_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms one_ball

/-- info: 'Poincare.Singular.example_repaired' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms example_repaired

open Lean in
run_cmd do
  for n in [``example_fails, ``example_target] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [
      (``example_repaired, ``one_ball), (``example_repaired, ``example_chart),
      (``example_repaired, ``Profile.regular), (``example_fails, ``Chart.blocked),
      (``Chart.blocked, ``Chart.singular), (``Chart.singular, ``Profile.critical),
      (``one_ball, ``finite), (``finite, ``Chart.congr), (``finite, ``Chart.repair),
      (``Chart.repair, ``Chart.fixed), (``Chart.repair, ``Chart.transformed),
      (``Chart.repair, ``Profile.regular_lift), (``Chart.fixed, ``lift_high),
      (``Chart.change, ``Profile.homeo), (``Profile.homeo, ``Profile.inj),
      (``Profile.homeo, ``Profile.onto), (``Profile.homeo, ``Profile.proper),
      (``Profile.regular_lift, ``Profile.regular), (``Profile.lifted, ``lift_mono),
      (``Profile.regular, ``Profile.derivative), (``Profile.regular, ``Profile.deriv_nonneg)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    let mut found := body.getUsedConstantsAsSet.contains dst
    -- As in Atlas.canonical, Lean can lift a structure field proof
    -- into a private auxiliary declaration belonging to the definition.
    if src == ``Profile.homeo then
      for aux in body.getUsedConstants do
        if src.isPrefixOf (privateToUserName aux) then
          let some term := (← getConstInfo aux).value? (allowOpaque := true) | continue
          if term.getUsedConstantsAsSet.contains dst then found := true
    unless found do throwError "Proof of {src} has lost {dst}"
    for forbidden in [``Balls.improve, ``Straighten.smoothing, ``Balls.Relative] do
      if body.getUsedConstantsAsSet.contains forbidden then
        throwError "Unexpected assumption or dependency {forbidden} in {src}"

end Poincare.Singular
