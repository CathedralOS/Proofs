import SmoothCharts

namespace Poincare.Balls
open Set Metric Topology
open Straighten
open scoped Manifold

/-- A single open embedding in Euclidean three-space. The correction is
fixed on the outer annulus, including the sphere of radius r. Regularity
over C must survive, but equality on C is not required. -/
def Relative : Prop :=
  ∀ (p : OpenPartialHomeomorph Model Model) (c : Model) (r : ℝ), 0 < r →
    p.source = ball c (2 * r) → p.target ⊆ ball 0 1 →
    ∀ C : Set Model, IsCompact C → C ⊆ closedBall c r → (∀ x ∈ C, Regular p x) →
    ∀ ε : ℝ, 0 < ε →
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p (p.source \ ball c r) ∧ (∀ x ∈ closedBall c r, dist (t x) (p x) < ε) ∧
      ∀ x ∈ C ∪ closedBall c (r / 2), Regular t x

theorem clearance {O : Set Model} (ho : IsOpen O) (bound : O ⊆ ball 0 1)
    {x : Model} (hx : x ∈ O) : 0 < infDist x Oᶜ / 2 := by
  obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ Model 1
  have ne : Oᶜ.Nonempty := by
    refine ⟨y, fun h ↦ ?_⟩
    have hlt := mem_ball.mp (bound h)
    rw [dist_zero_right] at hlt
    exact hy.not_ge hlt.le
  exact half_pos ((ho.isClosed_compl.notMem_iff_infDist_pos ne).mp (fun h ↦ h hx))

theorem margin {K : Set Model} (hk : IsCompact K) {f : Model → ℝ} (hf : Continuous f)
    (hp : ∀ x ∈ K, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, δ ≤ f x := by
  by_cases h : K.Nonempty
  · obtain ⟨x, hx, le⟩ := hk.exists_isMinOn h hf.continuousOn
    exact ⟨f x, hp x hx, fun _ hy ↦ le hy⟩
  exact ⟨1, one_pos, fun y hy ↦ (h ⟨y, hy⟩).elim⟩

theorem radius {c : Model} {r : ℝ} (hr : 0 < r) :
    closedBall c r ⊆ ball c (2 * r) :=
  closedBall_subset_ball (by linarith)

theorem inner {c : Model} {r : ℝ} (hr : 0 < r) :
    closedBall c (r / 2) ⊆ closedBall c r :=
  closedBall_subset_closedBall (half_le_self hr.le)

/-- Uniform approximation on the middle ball suffices to construct a
small ambient homeomorphism with compact support. -/
theorem improve (step : Relative) (p : OpenPartialHomeomorph Model Model) (c : Model)
    (r : ℝ) (hr : 0 < r) (hs : p.source = ball c (2 * r)) (bound : p.target ⊆ ball 0 1)
    (C : Set Model) (hc : IsCompact C) (sub : C ⊆ closedBall c r) (reg : ∀ x ∈ C, Regular p x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ F : Model ≃ₜ Model, EqOn F id (p '' closedBall c r)ᶜ ∧ (∀ y, dist (F y) y < ε) ∧
      ∀ x ∈ C ∪ closedBall c (r / 2), Regular (F ∘ p) x := by
  have dom : closedBall c r ⊆ p.source := hs.symm ▸ radius hr
  have comp := (isCompact_closedBall c r).image_of_continuousOn (p.continuousOn.mono dom)
  have inside : p '' closedBall c r ⊆ p.target := image_subset_iff.mpr (fun _ hx ↦ p.map_source (dom hx))
  obtain ⟨δ, hd, low⟩ := margin comp ((continuous_infDist_pt p.targetᶜ).div_const 2)
    (fun _ hy ↦ clearance p.open_target bound (inside hy))
  obtain ⟨t, same, fixed, close, smooth⟩ :=
    step p c r hr hs bound C hc sub reg (min ε δ) (lt_min he hd)
  let u := p.symm ≫ₕ t
  have source : u.source = p.target := by
    ext y
    exact ⟨fun hy ↦ hy.1, fun hy ↦ ⟨hy, same.symm ▸ p.map_target hy⟩⟩
  have moved (y : Model) (hy : y ∈ p.target) (h : p.symm y ∈ closedBall c r) :
      dist (u y) y < min ε δ := by
    have hlt := close _ h
    rw [p.right_inv hy] at hlt
    exact hlt
  have stay (y : Model) (hy : y ∈ p.target) (h : p.symm y ∉ closedBall c r) : u y = y :=
    (fixed ⟨p.map_target hy, fun hb ↦ h (ball_subset_closedBall hb)⟩).trans (p.right_inv hy)
  have near : ∀ y ∈ u.source, dist (u y) y < infDist y u.sourceᶜ / 2 := by
    rw [source]
    intro y hy
    by_cases h : p.symm y ∈ closedBall c r
    · exact (moved y hy h).trans_le ((min_le_right _ _).trans (low y ⟨_, h, p.right_inv hy⟩))
    rw [stay y hy h, dist_self]
    exact clearance p.open_target bound hy
  have ub : u.source ⊆ closedBall 0 1 := by rw [source]; exact bound.trans ball_subset_closedBall
  obtain ⟨F, fi, fo⟩ := Approximation.extend ub near
  rw [source] at fi fo
  refine ⟨F, ?_, ?_, ?_⟩
  · intro y hy
    by_cases h : y ∈ p.target
    · exact (fi h).trans (stay y h fun hb ↦ hy ⟨_, hb, p.right_inv h⟩)
    exact fo h
  · intro y
    by_cases h : y ∈ p.target
    · rw [fi h]
      by_cases hb : p.symm y ∈ closedBall c r
      · exact (moved y h hb).trans_le (min_le_left _ _)
      rw [stay y h hb, dist_self]
      exact he
    rw [fo h, id_eq, dist_self]
    exact he
  · intro x hx
    apply (smooth _ hx).congr
    have h := dom ((union_subset sub (inner hr)) hx)
    filter_upwards [p.open_source.mem_nhds h] with z hz
    change F (p z) = t z
    rw [fi (p.map_source hz)]
    change t (p.symm (p z)) = t z
    rw [p.left_inv hz]

end Poincare.Balls
