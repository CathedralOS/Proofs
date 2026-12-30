import Trace
import AlexanderCone

namespace Poincare.Cone
open DifferentialGeometry.Topology ConnectedSumQuotient Metric
open scoped Manifold ContDiff
universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace Model Y]

/-- An unparametrized exterior ball. Only the boundary as a set is marked. -/
def Exterior (d : BallChart 3 (𝓡 3) Y) : Prop :=
  ∃ H : d.Punctured ≃ₜ closedBall (0 : Model) 1,
    Set.range (fun z => (H (d.boundaryMap z) : Model)) = Metric.sphere (0 : Model) 1

/-- Correct the boundary by coning the inverse of both identification maps. -/
theorem marked (d : BallChart 3 (𝓡 3) Y) (a : Surface Model ≃ₜ Surface Model)
    (hd : Exterior d) :
    ∃ K : d.Punctured ≃ₜ closedBall (0 : Model) 1,
      ∀ z : Surface Model, (K (d.boundaryMap (a z)) : Model) = (z : Model) := by
  obtain ⟨H, image⟩ := hd
  let b (z : Surface Model) : Surface Model :=
    ⟨H (d.boundaryMap z), by unfold Surface; rw [← image]; exact ⟨z, rfl⟩⟩
  have inj : Function.Injective b := by
    intro x y he
    have e : (H (d.boundaryMap x) : Model) = (H (d.boundaryMap y) : Model) :=
      congrArg (fun z : Surface Model => z.val) he
    exact d.boundaryMap_injective (H.injective (Subtype.ext e))
  have surj : Function.Surjective b := by
    intro z
    obtain ⟨w, hw⟩ := show z.val ∈ Set.range (fun x => (H (d.boundaryMap x) : Model)) by
      rw [image]; exact z.property
    exact ⟨w, Subtype.ext hw⟩
  have cont : Continuous b := Continuous.subtype_mk
    (continuous_subtype_val.comp (H.continuous.comp d.continuous_boundaryMap)) _
  let B : Surface Model ≃ₜ Surface Model :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b ⟨inj, surj⟩) cont
  let J := (a.trans B).symm
  let C : closedBall (0 : Model) 1 ≃ₜ closedBall (0 : Model) 1 :=
    (ambient J).subtype (fun x => by
      change x ∈ closedBall (0 : Model) 1 ↔ extend J x ∈ closedBall (0 : Model) 1
      rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, norm_extend])
  refine ⟨H.trans C, fun z => ?_⟩
  change extend J ((a.trans B) z : Model) = (z : Model)
  simpa [J] using ray J ((a.trans B) z) 1 zero_le_one

/-- Pastes two complementary pieces by the given attaching homeomorphism.
    No smoothness or orientation assumption enters this gluing. -/
theorem refill [T2Space X] [CompactSpace X] [CompactSpace Y]
    (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
    (a : Surface Model ≃ₜ Surface Model) (hd : Exterior d) :
    ∃ H : ConnectedSumQuotient c d a ≃ₜ X, ∀ p : c.Punctured, H (inl c d a p) = p.val := by
  obtain ⟨K, boundary⟩ := marked d a hd
  have source (q : d.Punctured) : (K q : Model) ∈ c.chart.source :=
    c.closedBall_subset_source (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)
      (K q).property)
  let cap (q : d.Punctured) := c.chart (K q)
  have cont : Continuous cap := c.chart.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_subtype_val.comp K.continuous) source
  have seam (z : Surface Model) : cap (d.boundaryMap (a z)) = (c.boundaryMap z : X) :=
    congrArg c.chart (boundary z)
  let pieces : c.Punctured ⊕ d.Punctured → X := Sum.elim Subtype.val cap
  have ok : ∀ x y, adjunctionRel c.boundaryMap (d.boundaryMap ∘ a) x y → pieces x = pieces y := by
    rintro _ _ ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (seam z).symm
    exact seam z
  let glue : ConnectedSumQuotient c d a → X := Quot.lift pieces ok
  have continuous : Continuous glue := continuous_adjunction_lift _ _ ok
    (Continuous.sumElim continuous_subtype_val cont)
  have mixed (p : c.Punctured) (q : d.Punctured) (e : p.val = cap q) :
      inl c d a p = inr c d a q := by
    have unit : dist (K q : Model) 0 = 1 := le_antisymm (mem_closedBall.mp (K q).property)
      (le_of_not_gt fun lt => p.property ⟨_, mem_ball.mpr lt, e.symm⟩)
    let z : Surface Model := ⟨K q, mem_sphere.mpr unit⟩
    exact (inl_eq_inr_iff c d a p q).mpr
      ⟨z, Subtype.ext e.symm, K.injective (Subtype.ext (boundary z))⟩
  have inj : Function.Injective glue := by
    intro x y
    rcases jointly_surjective c d a x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
      rcases jointly_surjective c d a y with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · exact fun e => congrArg (inl c d a) (Subtype.ext e)
    · exact mixed p s
    · exact fun e => (mixed r q e.symm).symm
    exact fun e => congrArg (inr c d a) (K.injective (Subtype.ext
      (c.chart.toPartialEquiv.injOn (source q) (source s) e)))
  have surj : Function.Surjective glue := by
    intro x
    by_cases hx : x ∈ c.chart '' ball (0 : Model) 1
    · obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨q, eq⟩ := K.surjective ⟨v, ball_subset_closedBall hv⟩
      exact ⟨inr c d a q, congrArg c.chart (congrArg Subtype.val eq)⟩
    exact ⟨inl c d a ⟨x, hx⟩, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective glue ⟨inj, surj⟩)
    continuous, fun _ => rfl⟩

/-- info: 'Poincare.Cone.refill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refill

end Poincare.Cone
