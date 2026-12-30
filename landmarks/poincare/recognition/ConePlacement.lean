import ConeTransition

namespace Poincare.Cone
open DifferentialGeometry.Topology ThreeManifold.ConnectedSum SphereUnitFilling
open scoped Manifold ContDiff Topology
open Set Metric
universe u

variable {Y : Type u} [TopologicalSpace Y] [ChartedSpace Model Y]

/-- The homeomorphism is required to be regular at just one point. -/
def Patched (Y : Type u) [TopologicalSpace Y] [ChartedSpace Model Y] : Prop :=
  ∃ (h : Y ≃ₜ Poincare.Sphere) (y : Y), IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h y

def Round (X : Type u) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ Poincare.Sphere)

theorem Patched.round (patch : Patched Y) : Round Y := by
  obtain ⟨h, _, _⟩ := patch
  exact ⟨h⟩

theorem Patched.atPoint [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (patch : Patched Y) (x : Y) :
    ∃ h : Y ≃ₜ Poincare.Sphere, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ h x := by
  obtain ⟨h, y, reg⟩ := patch
  let _ : ConnectedSpace Y := h.connectedSpace_iff.mpr inferInstance
  obtain ⟨F, hit⟩ := Manifold.exists_diffeomorph_apply_eq_of_connectedSpace (I := 𝓡 3) x y
  rw [← hit] at reg
  exact ⟨F.toHomeomorph.trans h,
    IsLocalDiffeomorphAt.comp (K := 𝓡 3) (P := Poincare.Sphere) (F.isLocalDiffeomorph x) reg⟩

/-- Pull the patch to the center, then shrink the marked ball inside it. -/
theorem Patched.place [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (patch : Patched Y)
    (d : BallChart 3 (𝓡 3) Y) :
    ∃ (e : Y ≃ₜ Poincare.Sphere) (c : BallChart 3 (𝓡 3) Poincare.Sphere),
      ∀ x ∈ closedBall (0 : Model) 2, e (d.chart x) = c.chart x := by
  obtain ⟨h, p, center, agreed⟩ := patch.atPoint (d.chart 0)
  have zero : (0 : Model) ∈ d.chart.source :=
    d.closedBall_subset_source (mem_closedBall_self (by norm_num))
  have cont := d.chart.contMDiffOn_toFun.continuousOn.continuousAt
    (d.chart.open_source.mem_nhds zero)
  obtain ⟨r, hr, inside⟩ := Metric.mem_nhds_iff.mp
    (cont.preimage_mem_nhds (p.open_source.mem_nhds center))
  let a := min (r / 4) 1
  have pos : 0 < a := lt_min (by linarith) zero_lt_one
  have small : a ≤ 1 := min_le_right _ _
  let s := d.scale a pos small
  have lands (x : Model) (hx : x ∈ closedBall (0 : Model) 2) : s.chart x ∈ p.source := by
    dsimp only [s]
    rw [BallChart.scale_apply']
    apply inside
    rw [mem_ball, dist_zero_right, norm_smul_of_nonneg pos.le]
    have two : ‖x‖ ≤ 2 := by simpa only [mem_closedBall, dist_zero_right] using hx
    nlinarith [show a ≤ r / 4 from min_le_left _ _]
  let c : BallChart 3 (𝓡 3) Poincare.Sphere :=
    ⟨s.chart.trans p, fun x hx => ⟨s.closedBall_subset_source hx, lands x hx⟩⟩
  obtain ⟨F, scale⟩ := ballChartTransport_scale d a pos small
  refine ⟨F.toHomeomorph.trans h, c, fun x hx => ?_⟩
  exact (congrArg h (scale x hx)).trans (agreed (lands x hx))

theorem exterior_of_agreement {Z : Type*} [TopologicalSpace Z] [ChartedSpace Model Z]
    (d : BallChart 3 (𝓡 3) Y) (c : BallChart 3 (𝓡 3) Z) (e : Y ≃ₜ Z)
    (agree : ∀ x ∈ closedBall (0 : Model) 2, e (d.chart x) = c.chart x)
    (hc : Exterior c) : Exterior d := by
  let H := BallChart.puncturedHomeomorphOfImage d c e
    (chart_image_ball_of_closedBall_two' d c e agree)
  have bd (z : Surface Model) : H (d.boundaryMap z) = c.boundaryMap z :=
    Subtype.ext (chart_sphere_agreement_of_closedBall_two' d c e agree z)
  obtain ⟨K, im⟩ := hc
  refine ⟨H.trans K, ?_⟩
  simpa only [Homeomorph.trans_apply, bd] using im

theorem standard_exterior (P : S3) : Exterior (sphereBallChart P) := by
  let c : BallChart 3 (𝓡 3) Model :=
    ⟨(Diffeomorph.refl (𝓡 3) Model ∞).toPartialDiffeomorph, fun _ _ => trivial⟩
  have image : c.chart '' closedBall (0 : Model) 1 = closedBall (0 : Model) 1 :=
    image_id _
  let H := (capFill P c).trans (Homeomorph.setCongr image)
  have bd (z : Surface Model) :
      (H ((sphereBallChart P).boundaryMap (sphereAnti z)) : Model) = z.val :=
    congrArg Subtype.val (capFill_boundary P c z)
  refine ⟨H, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    have twice : sphereAnti (sphereAnti z) = z := neg_neg z
    have hz := bd (sphereAnti z)
    rw [twice] at hz
    change (H ((sphereBallChart P).boundaryMap z) : Model) ∈ Metric.sphere (0 : Model) 1
    rw [hz]
    exact (sphereAnti z).property
  exact fun hx => ⟨sphereAnti ⟨x, hx⟩, bd ⟨x, hx⟩⟩

theorem Patched.exterior [IsManifold (𝓡 3) ∞ Y] [T2Space Y] (patch : Patched Y)
    (d : BallChart 3 (𝓡 3) Y) (P : S3)
    (normalize : ∀ c : BallChart 3 (𝓡 3) S3,
      Manifold.BallChartTransport c (sphereBallChart P)) : Exterior d := by
  obtain ⟨e, c, agree⟩ := patch.place d
  obtain ⟨F, change⟩ := normalize c
  exact exterior_of_agreement d _ (e.trans F.toHomeomorph)
    (fun x hx => (congrArg F (agree x hx)).trans (change x hx)) (standard_exterior P)

/-- info: 'Poincare.Cone.Patched.exterior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Patched.exterior

end Poincare.Cone
