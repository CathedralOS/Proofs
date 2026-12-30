import Radial

namespace Poincare.Germ
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Radial Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

noncomputable abbrev Interval := Icc (0 : ℝ) (1 / 4)
noncomputable abbrev Half := Neck.S2 × Interval
local instance length_pos : Fact ((0 : ℝ) < 1 / 4) := ⟨by norm_num⟩

noncomputable def enter (r : Interval) : collarInterval :=
  ⟨r.val, by
    constructor
    · exact lt_of_lt_of_le (by norm_num : -(1/2 : ℝ) < 0) r.property.1
    exact lt_of_le_of_lt r.property.2 (by norm_num : (1 : ℝ)/4 < 1/2)⟩

noncomputable def includeHalf := Prod.map (id : Neck.S2 → Neck.S2) enter

theorem smooth_enter : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ enter := by
  intro r
  rw [ContMDiffAt.iff_comp_isImmersionAt (φ := Subtype.val)
    ((Manifold.IsImmersion.of_opens (I := 𝓘(ℝ)) (n := ∞) collarInterval).isImmersionAt _)]
  exact ⟨(continuous_subtype_val.subtype_mk _).continuousAt, contMDiff_subtypeVal_Icc r⟩

theorem smooth_include :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) ∞ includeHalf :=
  contMDiff_id.prodMap smooth_enter

-- The tangent map still sees the full normal direction at the endpoint.
theorem normal (r : Interval) :
    Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) enter r) := by
  let D : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
    mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Interval → ℝ) r
  have onto : Function.Surjective D := by
    intro t
    let e : EuclideanSpace ℝ (Fin 1) := (1 : TangentSpace (𝓡∂ 1) r)
    have one : D e = 1 := mfderiv_subtypeVal_Icc_one r
    exact ⟨t • e, by rw [map_smul, one, smul_eq_mul, mul_one]⟩
  have inj : Function.Injective D :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).mpr onto
  change Function.Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ)
    ((Subtype.val : collarInterval → ℝ) ∘ enter) r) at inj
  rw [mfderiv_comp r ((contMDiff_subtype_val (I := 𝓘(ℝ)) (n := ∞)).mdifferentiable (by simp) _)
    (smooth_enter.mdifferentiable (by simp) _)] at inj
  intro u v h
  exact inj (congrArg (mfderiv 𝓘(ℝ) 𝓘(ℝ) (Subtype.val : collarInterval → ℝ) (enter r)) h)

theorem full_rank (p : Half) :
    Function.Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) includeHalf p) := by
  let D : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) × ℝ :=
    mfderiv ((𝓡 2).prod (𝓡∂ 1)) ((𝓡 2).prod 𝓘(ℝ)) includeHalf p
  have inj : Function.Injective D := by
    unfold D includeHalf
    rw [mfderiv_prodMap mdifferentiableAt_id (smooth_enter.mdifferentiable (by simp) _),
      mfderiv_id]
    intro u v h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    exact Prod.ext hx (normal p.2 hy)
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp [Module.finrank_prod])).mp inj⟩

end Poincare.Germ
