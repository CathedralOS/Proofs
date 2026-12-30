import Embedding

namespace Poincare.Interiors
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Poincare.Embedding Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

noncomputable abbrev Radius := Icc ((1 : ℝ) / 4) 1
noncomputable abbrev Shell := Neck.S2 × Radius

theorem positive (r : Radius) : 0 < r.val :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) r.property.1

theorem bound (p : Shell) : ‖p.2.val • p.1.val‖ ≤ 1 := by
  rw [BallChart.norm_radial p.1 (positive p.2).le]
  exact p.2.property.2

noncomputable def ray : C(Shell, Recap.Ball) :=
  ⟨fun p => ⟨p.2.val • p.1.val, bound p⟩,
    ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst)).subtype_mk bound⟩

-- Use the recovered Omega calculation at the actual radii of the cap,
-- including the outer endpoint, outside the open ball chart.
theorem ray_injective : Function.Injective ray := by
  rintro ⟨z, r⟩ ⟨w, s⟩ h
  have eq : r.val • z.val = s.val • w.val := congrArg Subtype.val h
  exact Transported.radial_unique ℝ Neck.S2 Model (fun t x => t • x.val) norm Eq Eq Eq
    (fun _ _ _ => Eq.trans) (fun _ _ x h => congrArg (fun t : ℝ => t • x.val) h.symm)
    (fun _ _ _ => Eq.trans) (fun _ _ => congrArg norm)
    r.val s.val z w eq (BallChart.norm_radial z (positive r).le).symm
    (BallChart.norm_radial w (positive s).le)
    (fun _ _ h => Subtype.ext (smul_right_injective Model (positive r).ne' h))
    ((z, r) = (w, s)) (fun h k => Prod.ext k (Subtype.ext h))

theorem ray_norm (p : Shell) : ‖(ray p).val‖ = p.2.val :=
  BallChart.norm_radial p.1 (positive p.2).le

theorem hit_ray (z : Recap.Ball) : z ∈ range ray ↔ 1 / 4 ≤ ‖z.val‖ := by
  constructor
  · rintro ⟨p, rfl⟩
    rw [ray_norm]
    exact p.2.property.1
  intro hz
  have pos : 0 < ‖z.val‖ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hz
  let p : Neck.S2 := ⟨‖z.val‖⁻¹ • z.val, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le]
    exact inv_mul_cancel₀ pos.ne'⟩
  exact ⟨(p, ⟨‖z.val‖, hz, z.property⟩), Subtype.ext (smul_inv_smul₀ pos.ne' z.val)⟩

end Poincare.Interiors
