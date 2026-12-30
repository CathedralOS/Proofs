import Trace
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

-- A local parametrization may carry an arbitrary model space, including
-- the product model S² × ℝ on the entire collar.
theorem cancel {E H T X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace T] [ChartedSpace H T]
    [TopologicalSpace X] [ChartedSpace Model X]
    [TopologicalSpace Y] [ChartedSpace Model Y]
    {f : T → X} {g : X → Y} (p : T)
    (hf : IsLocalDiffeomorphAt I (𝓡 3) ∞ f p)
    (hg : IsLocalDiffeomorphAt I (𝓡 3) ∞ (g ∘ f) p) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g (f p) := by
  obtain ⟨k, hk, h⟩ := hf
  obtain ⟨l, hl, j⟩ := hg
  refine ⟨k.symm.trans l, ?_, ?_⟩
  · rw [h hk]
    exact ⟨k.toPartialEquiv.map_source hk,
      show k.symm (k p) ∈ l.source from (k.toPartialEquiv.left_inv hk).symm ▸ hl⟩
  intro q hq
  have eq : f (k.symm q) = q :=
    (h (k.toPartialEquiv.map_target hq.1)).trans (k.toPartialEquiv.right_inv hq.1)
  exact (congrArg g eq).symm.trans (j hq.2)

variable {M N M' N' : Type*} [TopologicalSpace M] [ChartedSpace Model M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace N] [ChartedSpace Model N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [TopologicalSpace M'] [ChartedSpace Model M']
  [IsManifold (𝓡 3) ∞ M'] [T2Space M'] [TopologicalSpace N'] [ChartedSpace Model N']
  [IsManifold (𝓡 3) ∞ N'] [T2Space N']

theorem move (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N)
    (c' : BallChart 3 (𝓡 3) M') (d' : BallChart 3 (𝓡 3) N')
    (a : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2)
    (F : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') (G : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N')
    (hf : ∀ x ∈ Metric.closedBall (0 : Model) 2, F (c.chart x) = c'.chart x)
    (hg : ∀ x ∈ Metric.closedBall (0 : Model) 2, G (d.chart x) = d'.chart x) :
    let _ := csChartedSpace c d a.toHomeomorph
    let _ := csChartedSpace c' d' a.toHomeomorph
    Nonempty (ConnectedSumQuotient c d a.toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯
      ConnectedSumQuotient c' d' a.toHomeomorph) := by
  let _ := csChartedSpace c d a.toHomeomorph
  let _ := csChartedSpace c' d' a.toHomeomorph
  let f := F.toHomeomorph
  let g := G.toHomeomorph
  let H := csTransport c c' d d' a f g hf hg
  have smooth : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
    intro q
    rcases interior_collar_cover c d a q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨p, rfl⟩
    · apply cancel (g := H) x (interiorLeft_isLocalDiffeomorph' c d a x)
      have eq : H ∘ interiorLeft c d a = interiorLeft c' d' a ∘
          (fun x : c.interior => (⟨f x, map_mem_interior' c c' f hf x⟩ : c'.interior)) :=
        funext (csTransport_interiorLeft c c' d d' a f g hf hg)
      rw [eq]
      exact (isLocalDiffeomorph_subtypeMap F _ _ (map_mem_interior' c c' f hf)
        (symm_map_mem_interior' c c' f hf) x).comp (K := 𝓡 3)
          (P := ConnectedSumQuotient c' d' a.toHomeomorph) (interiorLeft_isLocalDiffeomorph' c' d' a _)
    · apply cancel (g := H) y (interiorRight_isLocalDiffeomorph' c d a y)
      have eq : H ∘ interiorRight c d a = interiorRight c' d' a ∘
          (fun y : d.interior => (⟨g y, map_mem_interior' d d' g hg y⟩ : d'.interior)) :=
        funext (csTransport_interiorRight c c' d d' a f g hf hg)
      rw [eq]
      exact (isLocalDiffeomorph_subtypeMap G _ _ (map_mem_interior' d d' g hg)
        (symm_map_mem_interior' d d' g hg) y).comp (K := 𝓡 3)
          (P := ConnectedSumQuotient c' d' a.toHomeomorph) (interiorRight_isLocalDiffeomorph' c' d' a _)
    apply cancel (g := H) p (collarMap_isLocalDiffeomorph' c d a p)
    rw [show H ∘ collarMap c d a = collarMap c' d' a from
      funext (csTransport_collarMap c c' d d' a f g hf hg)]
    exact collarMap_isLocalDiffeomorph' c' d' a p
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective smooth H.bijective⟩

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

def Fixed : Prop :=
  ∀ (c d : BallChart 3 (𝓡 3) Poincare.Sphere) (a : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2),
    let _ := csChartedSpace c d a.toHomeomorph
    Spherical (ConnectedSumQuotient c d a.toHomeomorph)

theorem of_fixed (law : Fixed) : Isotopy.Binary.{u} := by
  intro M N _ _ _ _ _ _ _ _ c d a _ left right
  obtain ⟨f⟩ := left
  obtain ⟨g⟩ := right
  obtain ⟨c', hf⟩ := exists_ballChart_pullback c f.symm
  obtain ⟨d', hg⟩ := exists_ballChart_pullback d g.symm
  let _ := csChartedSpace c d a.toHomeomorph
  let _ := csChartedSpace c' d' a.toHomeomorph
  obtain ⟨H⟩ := move c' d' c d a f.symm g.symm hf hg
  obtain ⟨s⟩ := law c' d' a
  exact ⟨H.symm.trans s⟩

theorem fixed_iff : Fixed ↔ Isotopy.Binary.{0} := by
  refine ⟨of_fixed, ?_⟩
  intro law c d a
  have h : Spherical Poincare.Sphere := ⟨Diffeomorph.refl _ _ _⟩
  exact law c d a h h

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open Set Metric Filter

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem center (c : BallChart 3 (𝓡 3) M) : (0 : Model) ∈ c.chart.source :=
  c.closedBall_subset_source (Metric.mem_closedBall_self (by norm_num))

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem overlap (c d : BallChart 3 (𝓡 3) M) (same : c.chart 0 = d.chart 0) :
    (0 : Model) ∈ (d.chart.trans c.chart.symm).source :=
  ⟨center d, show d.chart 0 ∈ c.chart.target by rw [← same]; exact c.chart.map_source (center c)⟩

-- Move an entire ball by realizing the germ at its center. Shrinking both
-- charts by the same factor puts the marked balls inside the germ.
omit [IsManifold (𝓡 3) ∞ M] in
theorem positive (c d : BallChart 3 (𝓡 3) M) (same : c.chart 0 = d.chart 0)
    (pos : 0 < (fderiv ℝ (d.chart.trans c.chart.symm) 0).det) :
    Manifold.BallChartTransport c d := by
  let Q := d.chart.trans c.chart.symm
  have h0 : (0 : Model) ∈ Q.source := overlap c d same
  have eq : Q 0 = 0 := by
    change c.chart.symm (d.chart 0) = 0
    rw [← same]
    exact c.chart.left_inv (center c)
  obtain ⟨K, hK, _, compact, D, _, _, _, germ, support⟩ :=
    DifferentialGeometry.Analysis.exists_realizesGerm_of_contDiffOn_det_pos (n := 3)
      Q.open_source h0 Q.contMDiffOn_toFun.contDiffOn eq pos
  have cover : Metric.closedBall (0 : Model) 2 ∪ K ⊆ d.chart.source := by
    rintro x (hx | hx)
    · exact d.closedBall_subset_source hx
    exact (hK hx).1
  have ht : (0 : Model) ∈ Q.target := eq ▸ Q.map_source h0
  have local_eq : ∀ᶠ x in 𝓝 (Q.symm 0), D 1 x = Q x := by
    rw [show Q.symm 0 = 0 from (congrArg Q.symm eq.symm).trans (Q.left_inv h0)]
    exact germ
  have near : ∀ᶠ x in 𝓝 (0 : Model), x ∈ Q.target ∧ D 1 (Q.symm x) = x := by
    have hc := Q.contMDiffOn_invFun.continuousOn.continuousAt (Q.open_target.mem_nhds ht)
    filter_upwards [Q.open_target.mem_nhds ht, hc.eventually local_eq] with x hx e
    exact ⟨hx, e.trans (Q.right_inv hx)⟩
  obtain ⟨r, hr, ok⟩ := Metric.mem_nhds_iff.mp near
  obtain ⟨F, act⟩ := exists_diffeomorph_eqOn_of_modelDiffeomorph c d
    (S := Metric.ball (0 : Model) r) (D := D 1) compact cover (support 1)
    (fun x hx => (ok hx).1.2) (fun x hx => (ok hx).2)
  let a := min (r / 4) (1 / 2)
  have ha : 0 < a := lt_min (by linarith) (by norm_num)
  have small : a ≤ 1 := (min_le_right _ _).trans (by norm_num)
  refine ((ballChartTransport_scale c a ha small).trans ?_).trans
    (ballChartTransport_scale d a ha small).symm
  refine ⟨F, fun x hx => ?_⟩
  have inside : a • x ∈ Metric.ball (0 : Model) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    have two : ‖x‖ ≤ 2 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
    nlinarith [show a ≤ r / 4 from min_le_left _ _]
  rw [BallChart.scale_apply', act _ inside, BallChart.scale_apply']

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling
open scoped InnerProductSpace RealInnerProductSpace

-- Reflection through the polar axis negates exactly the stereographic
-- coordinates. This is an ambient map of S³, with no support constraint.
noncomputable def mirror (P : S3) (x : S3) : S3 :=
  ⟨(ℝ ∙ P.val).reflection x.val, by
    rw [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact norm_eq_of_mem_sphere x⟩

theorem twice (P : S3) : Function.Involutive (mirror P) := by
  intro x
  exact Subtype.ext (Submodule.reflection_reflection (ℝ ∙ P.val) x.val)

theorem regular (P : S3) : ContMDiff (𝓡 3) (𝓡 3) ∞ (mirror P) := by
  apply ContMDiff.codRestrict_sphere
  exact (ℝ ∙ P.val).reflection.contDiff.contMDiff.comp contMDiff_coe_sphere

noncomputable def reflect (P : S3) : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := mirror P
  invFun := mirror P
  left_inv := twice P
  right_inv := twice P
  contMDiff_toFun := regular P
  contMDiff_invFun := regular P

theorem mirror_stereo (P : S3) (x : Model) :
    reflect P ((stereographic' 3 P).symm x) = (stereographic' 3 P).symm (-x) := by
  let U : (ℝ ∙ P.val)ᗮ ≃ₗᵢ[ℝ] Model :=
    (OrthonormalBasis.fromOrthogonalSpanSingleton 3 (ne_zero_of_mem_unit_sphere P)).repr
  have hx : (ℝ ∙ P.val).reflection (U.symm x : E4) = -(U.symm x : E4) :=
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg (U.symm x).property
  have hp : (ℝ ∙ P.val).reflection P.val = P.val :=
    Submodule.reflection_mem_subspace_eq_self (Submodule.mem_span_singleton_self _)
  apply Subtype.ext
  change (ℝ ∙ P.val).reflection ((stereographic' 3 P).symm x : E4) =
    ((stereographic' 3 P).symm (-x) : E4)
  simp only [stereographic'_symm_apply, map_neg, Submodule.coe_neg, norm_neg, map_add, map_smul]
  rw [hx, hp]

theorem mirror_chart (P : S3) (x : Model) :
    (reflect P).symm ((sphereBallChart P).chart x) = (sphereBallChart P).chart (-x) := by
  change reflect P ((stereographic' 3 P).symm (-((2 : ℝ) • x))) =
    (stereographic' 3 P).symm (-((2 : ℝ) • -x))
  rw [mirror_stereo, smul_neg]

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling
open scoped InnerProductSpace

-- In dimension three precomposition with negation changes the sign.
theorem reverse_sign (f : Model → Model) (hf : DifferentiableAt ℝ f 0) :
    (fderiv ℝ (fun x : Model => f (-x)) 0).det = -(fderiv ℝ f 0).det := by
  have hd : HasFDerivAt f (fderiv ℝ f 0) (- (0 : Model)) := by
    rw [neg_zero]
    exact hf.hasFDerivAt
  have eq : fderiv ℝ (fun x : Model => f (-x)) 0 = (-1 : ℝ) • fderiv ℝ f 0 := by
    rw [show (fun x : Model => f (-x)) = f ∘ (Neg.neg : Model → Model) from rfl,
      (hd.comp (0 : Model) (hasFDerivAt_id (𝕜 := ℝ) (0 : Model)).neg).fderiv]
    apply ContinuousLinearMap.ext
    intro x
    simp
  rw [eq]
  change LinearMap.det ((-1 : ℝ) • (fderiv ℝ f 0).toLinearMap) =
    -LinearMap.det (fderiv ℝ f 0).toLinearMap
  rw [LinearMap.det_smul]
  norm_num [Model]

theorem centered (c : BallChart 3 (𝓡 3) S3) (P : S3)
    (h : c.chart 0 = (sphereBallChart P).chart 0) :
    Manifold.BallChartTransport c (sphereBallChart P) := by
  let d := sphereBallChart P
  let Q := d.chart.trans c.chart.symm
  have h0 : (0 : Model) ∈ Q.source := overlap c d h
  have nonzero : (fderiv ℝ Q 0).det ≠ 0 :=
    DifferentialGeometry.Analysis.det_fderiv_ne_zero_of_partialDiffeomorph Q h0
  rcases lt_or_gt_of_ne nonzero with negative | pos
  · let d' := BallChart.pullback d (reflect P)
    have alt (x : Model) : d'.chart x = d.chart (-x) :=
      (BallChart.pullback_apply d (reflect P) x).trans (mirror_chart P x)
    have same : c.chart 0 = d'.chart 0 := by rw [alt, neg_zero]; exact h
    have eq : (d'.chart.trans c.chart.symm : Model → Model) = fun x => Q (-x) :=
      funext fun x => congrArg c.chart.symm (alt x)
    have pos' : 0 < (fderiv ℝ (d'.chart.trans c.chart.symm) 0).det := by
      rw [eq, reverse_sign]
      · exact neg_pos.mpr negative
      exact (Q.contMDiffOn_toFun.contDiffOn.contDiffAt (Q.open_source.mem_nhds h0)).differentiableAt
        (by simp)
    exact (positive c d' same pos').trans
      ⟨reflect P, fun x _ => BallChart.map_pullback d (reflect P) x⟩
  exact positive c d h pos

theorem normalize (c : BallChart 3 (𝓡 3) S3) (P : S3) :
    Manifold.BallChartTransport c (sphereBallChart P) := by
  obtain ⟨F, hit⟩ := Manifold.exists_diffeomorph_apply_eq_of_connectedSpace (I := 𝓡 3)
    (c.chart 0) ((sphereBallChart P).chart 0)
  let c' := BallChart.pullback c F.symm
  have eq (x : Model) : F (c.chart x) = c'.chart x :=
    (BallChart.pullback_apply c F.symm x).symm
  have t : Manifold.BallChartTransport c c' := ⟨F, fun x _ => eq x⟩
  exact t.trans (centered c' P ((eq 0).symm.trans hit))

def AtPole (P : S3) : Prop :=
  ∀ a : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2,
    let d := sphereBallChart P
    let _ := csChartedSpace d d a.toHomeomorph
    Spherical (ConnectedSumQuotient d d a.toHomeomorph)

theorem fixed_at (P : S3) (law : AtPole P) : Fixed := by
  intro c d a
  let t := sphereBallChart P
  let _ := csChartedSpace c d a.toHomeomorph
  let _ := csChartedSpace t t a.toHomeomorph
  obtain ⟨F, hf⟩ := normalize c P
  obtain ⟨G, hg⟩ := normalize d P
  obtain ⟨H⟩ := move c d t t a F G hf hg
  obtain ⟨s⟩ := law a
  exact ⟨H.trans s⟩

theorem at_pole (P : S3) (law : AtPole P) : Isotopy.Binary.{u} :=
  of_fixed (fixed_at P law)

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling

abbrev Angle := Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2

-- Only the retained closed half-sphere matters. Require a homeomorphism,
-- smooth and invertible on its interior, with a prescribed half-open collar.
def Extends (P : S3) (a b : Angle) : Prop :=
  let d := sphereBallChart P
  ∃ (G : d.Punctured ≃ₜ d.Punctured)
    (g : d.interior ≃ₘ⟮𝓡 3, 𝓡 3⟯ d.interior),
    (∀ x, G (d.interiorToPunctured x) = d.interiorToPunctured (g x)) ∧
    (∀ z r (hr : r ∈ Set.Ico 1 (3 / 2 : ℝ)),
      G (d.radialMap (a z) r ⟨hr.1, hr.2.le.trans (by norm_num)⟩) =
        d.radialMap (b z) r ⟨hr.1, hr.2.le.trans (by norm_num)⟩)

theorem change_angle (P : S3) (a b : Angle) (h : Extends P a b) :
    let d := sphereBallChart P
    let _ := csChartedSpace d d a.toHomeomorph
    let _ := csChartedSpace d d b.toHomeomorph
    Nonempty (ConnectedSumQuotient d d a.toHomeomorph ≃ₘ⟮𝓡 3, 𝓡 3⟯
      ConnectedSumQuotient d d b.toHomeomorph) := by
  let d := sphereBallChart P
  let _ := csChartedSpace d d a.toHomeomorph
  let _ := csChartedSpace d d b.toHomeomorph
  obtain ⟨G, g, inside, onRays⟩ := h
  have edge (z : Neck.S2) : G (d.boundaryMap (a z)) = d.boundaryMap (b z) := by
    have base (w : Neck.S2) : d.radialMap w 1 (by constructor <;> norm_num) = d.boundaryMap w := by
      apply Subtype.ext
      change d.chart ((1 : ℝ) • (w : Model)) = d.chart w
      rw [one_smul]
    rw [← base, ← base]
    exact onRays z 1 (by constructor <;> norm_num)
  let H := homeomorphOfPuncturedHomeomorph d d d d a.toHomeomorph b.toHomeomorph
    (Homeomorph.refl _) G (Homeomorph.refl _) (fun _ => rfl) edge
  have smooth : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ H := by
    intro q
    rcases interior_collar_cover d d a q with ⟨x, rfl⟩ | ⟨y, rfl⟩ | ⟨p, rfl⟩
    · apply cancel (g := H) x (interiorLeft_isLocalDiffeomorph' d d a x)
      exact interiorLeft_isLocalDiffeomorph' d d b x
    · apply cancel (g := H) y (interiorRight_isLocalDiffeomorph' d d a y)
      have eq : H ∘ interiorRight d d a = interiorRight d d b ∘ g :=
        funext fun x => congrArg (inr d d b.toHomeomorph) (inside x)
      rw [eq]
      exact (g.isLocalDiffeomorph y).comp (𝓡 3) _ (interiorRight_isLocalDiffeomorph' d d b _)
    apply cancel (g := H) p (collarMap_isLocalDiffeomorph' d d a p)
    have eq : H ∘ collarMap d d a = collarMap d d b := by
      funext p
      simp only [Function.comp_apply]
      rcases le_or_gt 0 (p.2 : ℝ) with hp | hp
      · rw [collarMap_of_nonneg d d a _ hp, collarMap_of_nonneg d d b _ hp]
        rfl
      rw [collarMap_of_neg d d a _ hp, collarMap_of_neg d d b _ hp]
      exact congrArg (inr d d b.toHomeomorph) (onRays p.1 _ (collar_right_radius p.2 hp.le))
    rw [eq]
    exact collarMap_isLocalDiffeomorph' d d b p
  exact ⟨IsLocalDiffeomorph.diffeomorphOfBijective smooth H.bijective⟩

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling

theorem place {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
    [IsManifold (𝓡 3) ∞ M] [T2Space M]
    (c : BallChart 3 (𝓡 3) M) (P : S3) (e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) :
    ∃ F : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, ∀ x ∈ Metric.closedBall (0 : Model) 2,
      F ((sphereBallChart P).chart x) = c.chart x := by
  obtain ⟨c', he⟩ := exists_ballChart_pullback c e
  obtain ⟨f, hf⟩ := (normalize c' P).symm
  refine ⟨f.trans e, fun x hx => ?_⟩
  exact (congrArg e (hf x hx)).trans (he x hx)

theorem canonical (P : S3) :
    let d := sphereBallChart P
    let _ := csChartedSpace d d boundaryAttachment.1.toHomeomorph
    Spherical (ConnectedSumQuotient d d boundaryAttachment.1.toHomeomorph) := by
  let X := standardThreeSphereLift.{0}
  let c := (orientedBallChart X).toBallChart
  let d := sphereBallChart P
  let a := boundaryAttachment.1
  let _ := csChartedSpace d d a.toHomeomorph
  let _ := csChartedSpace c c a.toHomeomorph
  let e : S3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.Carrier := standardThreeSphereLiftDiffeomorph
  obtain ⟨F, hf⟩ := place c P e
  obtain ⟨H⟩ := move d d c c a F F hf hf
  obtain ⟨u⟩ := nonempty_diffeomorph_connectedSum_sphere_right_unit X
  exact ⟨(H.trans u).trans e.symm⟩

def Filling (P : S3) : Prop :=
  ∀ a : Angle, Extends P a boundaryAttachment.1

theorem from_filling (P : S3) (fill : Filling P) : Isotopy.Binary.{u} := by
  apply at_pole P
  intro a
  let d := sphereBallChart P
  let _ := csChartedSpace d d a.toHomeomorph
  let _ := csChartedSpace d d boundaryAttachment.1.toHomeomorph
  obtain ⟨H⟩ := change_angle P a boundaryAttachment.1 (fill a)
  obtain ⟨f⟩ := canonical P
  exact ⟨H.trans f⟩

/-- info: 'Poincare.Binary.normalize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize

/-- info: 'Poincare.Binary.from_filling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_filling

end Poincare.Binary
