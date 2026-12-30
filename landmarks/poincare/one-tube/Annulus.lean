import Joint

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

abbrev Sleeve := Neck.S2 × Set.Icc (0 : ℝ) 1

noncomputable def radius (t : Icc (0 : ℝ) 1) : ℝ := (1 + 3 * t.val) / 4

theorem bounds (t : Icc (0 : ℝ) 1) : 1 / 4 ≤ radius t ∧ radius t ≤ 1 := by
  unfold radius
  constructor <;> linarith [t.property.1, t.property.2]

noncomputable def half (s : Bool) : C(Sleeve, Band) :=
  ⟨fun z => ⟨(z.1, ⟨if s then z.2.val else -z.2.val,
    by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
       constructor <;> linarith [z.2.property.1, z.2.property.2]⟩),
    by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, mem_Icc] <;>
       constructor <;> linarith [z.2.property.1, z.2.property.2]⟩, by cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

theorem half_injective (s : Bool) : Function.Injective (half s) := by
  intro x y h
  have ht := congrArg (fun z : Band => z.val.2.val) h
  refine Prod.ext (congrArg (fun z : Band => z.val.1) h) (Subtype.ext ?_)
  cases s <;> simpa [half] using ht

theorem half_rim (s t : Bool) (z : Sleeve) :
    half s z = rim t z.1 ↔ s = t ∧ z.2.val = 1 := by
  constructor
  · intro h
    have ht := congrArg (fun z : Band => z.val.2.val) h
    cases s <;> cases t <;> simp [half, rim, SphericalTubeSystem.boundaryLevel] at ht ⊢ <;>
      first | exact ht | linarith [z.2.property.1]
  · rintro ⟨rfl, h⟩
    refine Subtype.ext (Prod.ext rfl (Subtype.ext ?_))
    cases s <;> simp [half, rim, SphericalTubeSystem.boundaryLevel, h]

noncomputable def center (z : Neck.S2) : Sleeve := (z, ⟨0, by simp⟩)

theorem half_meet (x y : Sleeve) :
    half false x = half true y ↔ ∃ z, x = center z ∧ y = center z := by
  constructor
  · intro h
    have hp : x.1 = y.1 := congrArg (fun z : Band => z.val.1) h
    have ht : -x.2.val = y.2.val := congrArg (fun z : Band => z.val.2.val) h
    refine ⟨x.1, Prod.ext rfl (Subtype.ext ?_), Prod.ext hp.symm (Subtype.ext ?_)⟩ <;>
      change _ = (0 : ℝ) <;> linarith [x.2.property.1, y.2.property.1]
  · rintro ⟨z, rfl, rfl⟩
    exact Subtype.ext (Prod.ext rfl (Subtype.ext (neg_zero : -(0 : ℝ) = 0)))

theorem halves (z : Band) : ∃ s x, half s x = z := by
  rcases le_total 0 z.val.2.val with h | h
  · exact ⟨true, (z.val.1, ⟨z.val.2.val, h, z.property.2⟩), rfl⟩
  · exact ⟨false, (z.val.1, ⟨-z.val.2.val, neg_nonneg.mpr h, by linarith [z.property.1]⟩),
      Subtype.ext (Prod.ext rfl (Subtype.ext (neg_neg _)))⟩

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

noncomputable def radial (z : Sleeve) : ClosedCell 3 :=
  ⟨radius z.2 • ((E.capping.attaching (a, s)).symm z.1).val, by
    rw [norm_smul_of_nonneg (by linarith [(bounds z.2).1]),
      show ‖((E.capping.attaching (a, s)).symm z.1).val‖ = 1 by
        simpa only [Metric.mem_sphere, dist_zero_right] using ((E.capping.attaching (a, s)).symm z.1).property,
      mul_one]
    exact (bounds z.2).2⟩

theorem continuous_radial : Continuous (radial E a s) := by
  unfold radial radius
  exact Continuous.subtype_mk ((by fun_prop : Continuous (fun z : Sleeve => (1 + 3 * z.2.val) / 4)).smul
    (continuous_subtype_val.comp ((E.capping.attaching (a, s)).symm.continuous.comp continuous_fst))) _

theorem radial_norm (z : Sleeve) : ‖(radial E a s z).val‖ = radius z.2 := by
  unfold radial
  rw [norm_smul_of_nonneg (by linarith [(bounds z.2).1])]
  simp

theorem radial_injective : Function.Injective (radial E a s) := by
  intro x y eq
  have hr : radius x.2 = radius y.2 := (radial_norm E a s x).symm.trans
    ((congrArg (fun z : ClosedCell 3 => ‖z.val‖) eq).trans (radial_norm E a s y))
  have h : radius x.2 • ((E.capping.attaching (a, s)).symm x.1).val =
      radius y.2 • ((E.capping.attaching (a, s)).symm y.1).val := congrArg Subtype.val eq
  rw [← hr] at h
  refine Prod.ext ((E.capping.attaching (a, s)).symm.injective (Subtype.ext ?_)) (Subtype.ext ?_)
  · exact smul_right_injective (M := Model) (by linarith [(bounds x.2).1] : radius x.2 ≠ 0) h
  · unfold radius at hr
    linarith

theorem radial_range (z : ClosedCell 3) (h : 1 / 4 ≤ ‖z.val‖) :
    ∃ x, radial E a s x = z := by
  have nz : z.val ≠ 0 := norm_pos_iff.mp (by linarith)
  let u : Neck.S2 := ⟨‖z.val‖⁻¹ • z.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]⟩
  let t : Icc (0 : ℝ) 1 := ⟨(4 * ‖z.val‖ - 1) / 3, by constructor <;> linarith [z.property]⟩
  have hr : radius t = ‖z.val‖ := by
    unfold radius t
    ring
  refine ⟨((E.capping.attaching (a, s)) u, t), Subtype.ext ?_⟩
  change radius t • ((E.capping.attaching (a, s)).symm ((E.capping.attaching (a, s)) u)).val = _
  rw [Diffeomorph.symm_apply_apply, hr]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) _

end Poincare.OneTube
