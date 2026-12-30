import Normalize

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling
open scoped RealInnerProductSpace

theorem recover (P : S3) (x : (sphereBallChart P).Punctured) :
    -((stereographic' 3 P).symm (capPoint P x)) = (x : S3) := by
  rw [capPoint_apply, (stereographic' 3 P).left_inv
    (mem_source_stereographic P (neg_mem_compl_of_mem_punctured P x)), neg_neg]

theorem coord_inj (P : S3) : Function.Injective (capPoint P) := by
  intro x y h
  exact Subtype.ext ((recover P x).symm.trans
    ((congrArg (fun v : Metric.closedBall (0 : E3) 2 => -((stereographic' 3 P).symm v)) h).trans
      (recover P y)))

noncomputable def coord (P : S3) :
    (sphereBallChart P).Punctured ≃ₜ Metric.closedBall (0 : E3) 2 :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (capPoint P) ⟨coord_inj P, capPoint_surjective P⟩)
    (continuous_capPoint P)

theorem preserves_interior (P : S3) (x y : (sphereBallChart P).Punctured)
    (norm : ‖(capPoint P x : E3)‖ = ‖(capPoint P y : E3)‖) :
    (x : S3) ∈ (sphereBallChart P).interior ↔ (y : S3) ∈ (sphereBallChart P).interior := by
  rw [mem_interior_iff, mem_interior_iff, ← recover P x, ← recover P y]
  simp only [coe_neg_sphere, inner_neg_left, inner_stereographic_symm_apply, norm]

theorem regular_inside (P : S3) (D : Model ≃ₘ[ℝ] Model)
    (f : (sphereBallChart P).interior → (sphereBallChart P).interior)
    (act : ∀ x, stereographic' 3 P (-(f x : S3)) = D (stereographic' 3 P (-(x : S3)))) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ f := by
  let d := sphereBallChart P
  let anti := Manifold.sphereAntipodalDiffeomorph (n := 3) (E := E4)
  have h : ContMDiff (𝓡 3) (𝓡 3) ∞ (fun x : d.interior =>
      stereographic' 3 P (-(x : S3))) := by
    intro x
    exact ((isLocalDiffeomorphAt_stereographic P
      (neg_ne_pole_of_mem_interior x.2)).contMDiffAt).comp x
        (anti.contMDiff.comp contMDiff_subtype_val).contMDiffAt
  apply (ContMDiff.subtypeVal_comp_iff d.interior _).mp
  have eq : Subtype.val ∘ f = fun x : d.interior =>
      -((stereographic' 3 P).symm (D (stereographic' 3 P (-(x : S3))))) := by
    funext x
    rw [← act]
    exact (recover P (d.interiorToPunctured (f x))).symm
  rw [eq]
  exact anti.contMDiff.comp
    ((contMDiffOn_univ.mp (contMDiffOn_stereographic_symm P)).comp (D.contMDiff.comp h))

theorem lifts (P : S3) (D : Model ≃ₘ[ℝ] Model) (hn : ∀ x, ‖D x‖ = ‖x‖) :
    let d := sphereBallChart P
    ∃ (G : d.Punctured ≃ₜ d.Punctured) (g : d.interior ≃ₘ⟮𝓡 3, 𝓡 3⟯ d.interior),
      (∀ x, G (d.interiorToPunctured x) = d.interiorToPunctured (g x)) ∧
      ∀ x, (capPoint P (G x) : E3) = D (capPoint P x) := by
  let d := sphereBallChart P
  let B : Metric.closedBall (0 : E3) 2 ≃ₜ Metric.closedBall (0 : E3) 2 :=
    D.toHomeomorph.subtype (fun x => by
      change x ∈ Metric.closedBall (0 : E3) 2 ↔ D x ∈ Metric.closedBall (0 : E3) 2
      rw [Metric.mem_closedBall, Metric.mem_closedBall, dist_zero_right, dist_zero_right, hn])
  let G := (coord P).trans (B.trans (coord P).symm)
  have act (x : d.Punctured) : (capPoint P (G x) : E3) = D (capPoint P x) := by
    exact congrArg Subtype.val ((coord P).apply_symm_apply (B (coord P x)))
  have act' (x : d.Punctured) : (capPoint P (G.symm x) : E3) = D.symm (capPoint P x) := by
    apply D.injective
    change D (capPoint P (G.symm x)) = D (D.symm (capPoint P x))
    rw [← act, G.apply_symm_apply, D.apply_symm_apply]
  have hp (x : d.Punctured) : (x : S3) ∈ d.interior ↔ (G x : S3) ∈ d.interior :=
    preserves_interior P x (G x) (by rw [act, hn])
  have hp' (x : d.Punctured) : (x : S3) ∈ d.interior ↔ (G.symm x : S3) ∈ d.interior := by
    simpa only [G.apply_symm_apply] using (hp (G.symm x)).symm
  let f (x : d.interior) : d.interior :=
    ⟨G (d.interiorToPunctured x), (hp (d.interiorToPunctured x)).mp x.2⟩
  let i (x : d.interior) : d.interior :=
    ⟨G.symm (d.interiorToPunctured x), (hp' (d.interiorToPunctured x)).mp x.2⟩
  let g : d.interior ≃ₘ⟮𝓡 3, 𝓡 3⟯ d.interior :=
    { toFun := f
      invFun := i
      left_inv := fun x => Subtype.ext (congrArg (fun z : d.Punctured => (z : S3)) (G.symm_apply_apply (d.interiorToPunctured x)))
      right_inv := fun x => Subtype.ext (congrArg (fun z : d.Punctured => (z : S3)) (G.apply_symm_apply (d.interiorToPunctured x)))
      contMDiff_toFun := regular_inside P D f (fun x => act (d.interiorToPunctured x))
      contMDiff_invFun := regular_inside P D.symm i (fun x => act' (d.interiorToPunctured x)) }
  exact ⟨G, g, fun _ => rfl, act⟩

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling

-- Exactly the conclusion of DifferentialGeometry's
-- Diffeomorph.exists_norm_preserving_diffeomorph_extension_sphere_collar.
section
open Set
local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "S2" => Metric.sphere (0 : E3) 1

def Shell : Prop :=
  ∀ (f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2),
    ∃ D : E3 ≃ₘ[ℝ] E3, (∀ x, ‖D x‖ = ‖x‖) ∧
      ∀ (z : S2) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        D (r • (z : E3)) = r • (f z : E3)

end

theorem shell_extends (shell : Shell) (P : S3) (a b : Angle) : Extends P a b := by
  obtain ⟨D, norm, collar⟩ := shell (a.symm.trans b)
  let L := Manifold.scaleDiffeomorph (1 / 2) (by norm_num)
  let R := Manifold.scaleDiffeomorph 2 (by norm_num)
  let E := (L.trans D).trans R
  have formula (x : Model) : E x = (2 : ℝ) • D ((1 / 2 : ℝ) • x) := rfl
  have norm' (x : Model) : ‖E x‖ = ‖x‖ := by
    rw [formula, norm_smul, norm, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    ring
  obtain ⟨G, g, inside, act⟩ := lifts P E norm'
  refine ⟨G, g, inside, fun z r hr => ?_⟩
  have pos : 0 < r := lt_of_lt_of_le zero_lt_one hr.1
  have bounds : 1 / r ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    constructor
    · rw [le_div_iff₀ pos]
      linarith [hr.2]
    rw [div_le_iff₀ pos]
    linarith [hr.1]
  apply coord_inj P
  apply Subtype.ext
  rw [act, capPoint_radial P (a z) hr.1, capPoint_radial P (b z) hr.1,
    formula, smul_smul, show (1 / 2 : ℝ) * (2 / r) = 1 / r by ring, collar _ _ bounds]
  rw [smul_smul, show (2 : ℝ) * (1 / r) = 2 / r by ring]
  simp

theorem binary (shell : Shell) : Isotopy.Binary.{u} := by
  obtain ⟨P, hP⟩ := (NormedSpace.sphere_nonempty (E := E4) (x := 0) (r := 1)).mpr (by norm_num)
  exact from_filling ⟨P, hP⟩ (fun a => shell_extends shell _ a boundaryAttachment.1)

end Poincare.Binary

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling

theorem orthogonal_extends (P : S3) (a b : Angle) (L : Model ≃ₗᵢ[ℝ] Model)
    (act : ∀ z, L (a z : Model) = (b z : Model)) : Extends P a b := by
  obtain ⟨G, g, inside, eq⟩ := lifts P L.toContinuousLinearEquiv.toDiffeomorph L.norm_map
  refine ⟨G, g, inside, fun z r hr => ?_⟩
  apply coord_inj P
  apply Subtype.ext
  rw [eq, capPoint_radial P (a z) hr.1, capPoint_radial P (b z) hr.1]
  change L ((2 / r) • (a z : Model)) = (2 / r) • (b z : Model)
  rw [map_smul, act]

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace Model X] [IsManifold (𝓡 3) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace Model Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y]

theorem orthogonal (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
    (a : Angle) (L : Model ≃ₗᵢ[ℝ] Model) (ha : ∀ z, (a z : Model) = L (z : Model)) :
    let _ := csChartedSpace c d a.toHomeomorph
    Spherical X → Spherical Y → Spherical (ConnectedSumQuotient c d a.toHomeomorph) := by
  let _ := csChartedSpace c d a.toHomeomorph
  rintro _ ⟨f⟩ ⟨g⟩
  obtain ⟨p, hp⟩ := (NormedSpace.sphere_nonempty (E := E4) (x := 0) (r := 1)).mpr (by norm_num)
  let P : S3 := ⟨p, hp⟩
  let t := sphereBallChart P
  let b := boundaryAttachment.1
  let _ := csChartedSpace t t a.toHomeomorph
  let _ := csChartedSpace t t b.toHomeomorph
  have ext : Extends P a b := by
    apply orthogonal_extends P a b (L.symm.trans (LinearIsometryEquiv.neg ℝ))
    intro z
    change -(L.symm (a z : Model)) = (sphereAnti z : Model)
    rw [ha, L.symm_apply_apply, sphereAnti_eq_neg]
    rfl
  obtain ⟨F, hf⟩ := place c P f.symm
  obtain ⟨G, hg⟩ := place d P g.symm
  obtain ⟨H⟩ := move t t c d a F G hf hg
  obtain ⟨A⟩ := change_angle P a b ext
  obtain ⟨R⟩ := canonical P
  exact ⟨(H.symm.trans A).trans R⟩

/-- info: 'Poincare.Binary.orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms orthogonal

end Poincare.Binary

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_shell (h : Binary.Shell) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_leaf_gluing (Binary.binary h) traces approximation model

/-- info: 'Poincare.from_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms from_shell

open Lean in
run_cmd do
  for (src, dst) in [
      (``from_shell, ``from_leaf_gluing), (``from_shell, ``Binary.binary),
      (``Binary.binary, ``Binary.shell_extends), (``Binary.binary, ``Binary.from_filling),
      (``Binary.shell_extends, ``Binary.lifts), (``Binary.lifts, ``Binary.regular_inside),
      (``Binary.from_filling, ``Binary.change_angle), (``Binary.from_filling, ``Binary.canonical),
      (``Binary.from_filling, ``Binary.at_pole), (``Binary.at_pole, ``Binary.of_fixed),
      (``Binary.of_fixed, ``Binary.move), (``Binary.canonical, ``Binary.place),
      (``Binary.place, ``Binary.normalize), (``Binary.normalize, ``Binary.centered),
      (``Binary.centered, ``Binary.positive), (``Binary.centered, ``Binary.mirror_chart),
      (``Binary.canonical, ``DifferentialGeometry.Topology.nonempty_diffeomorph_connectedSum_sphere_right_unit)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

run_cmd Replay.paths ``from_shell [`Normalize,
  `Trace, `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ,
  `Radial, `Flanks, `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune,
  `Recap, `Bridge, `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare

namespace Poincare.Binary
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open Isotopy
open scoped Manifold ContDiff Topology
universe u v

open SphereUnitFilling

-- A negative determinant cannot feed positive-germ extension before
-- reflecting. The reflection has to act on the marked chart.
example (c d : BallChart 3 (𝓡 3) S3) (_h : c.chart 0 = d.chart 0)
    (negative : (fderiv ℝ (d.chart.trans c.chart.symm) 0).det < 0) :
    (fderiv ℝ (d.chart.trans c.chart.symm) 0).det ≠ 0 := by
  fail_if_success have _ := positive c d _h negative
  exact ne_of_lt negative

-- Agreement on the wrong angle (no inverse) does not yield b z.
example (a b : Angle) (z : Neck.S2) :
    ∃ f : Angle, f (a z) = b z := by
  fail_if_success exact ⟨a.trans b, rfl⟩
  exact ⟨a.symm.trans b, by simp⟩

-- Without the half-scale, the boundary itself misses the permitted shell.
example : ¬ ∀ r : ℝ, r ∈ Set.Ico 1 (3 / 2 : ℝ) → 2 / r ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
  intro bad
  have edge := bad 1 (by constructor <;> norm_num)
  norm_num at edge

end Poincare.Binary
