import ReceiveRays
import Mathlib.Analysis.Normed.Module.RCLike.Real

namespace Poincare.Cone
noncomputable section

open Metric Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev Surface (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

def direction (x : E) (h : x ≠ 0) : Surface E :=
  ⟨‖x‖⁻¹ • x, by
    rw [mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

theorem radial (x : E) (h : x ≠ 0) : ‖x‖ • (direction x h : E) = x :=
  smul_inv_smul₀ (norm_ne_zero_iff.mpr h) x

variable (f : Surface E ≃ₜ Surface F)

open Classical in
def extend (x : E) : F :=
  if h : x ≠ 0 then ‖x‖ • (f (direction x h) : F) else 0

@[simp] theorem center : extend f 0 = 0 := by simp [extend]

theorem off (x : E) (h : x ≠ 0) :
    extend f x = ‖x‖ • (f (direction x h) : F) := by rw [extend, dite_eq_left h]

theorem norm_extend (x : E) : ‖extend f x‖ = ‖x‖ := by
  by_cases h : x ≠ 0
  · rw [off f x h, norm_smul_of_nonneg (norm_nonneg _), norm_eq_of_mem_sphere, mul_one]
  simp [not_ne_iff.mp h]

theorem ray (z : Surface E) (r : ℝ) (hr : 0 ≤ r) :
    extend f (r • (z : E)) = r • (f z : F) := by
  rcases hr.eq_or_lt with eq | pos
  · simp [← eq]
  have n : ‖r • (z : E)‖ = r := by
    rw [norm_smul_of_nonneg pos.le, norm_eq_of_mem_sphere, mul_one]
  have nz : r • (z : E) ≠ 0 := norm_ne_zero_iff.mp (n.symm ▸ pos.ne')
  have d : direction (r • (z : E)) nz = z := by
    apply Subtype.ext
    change ‖r • (z : E)‖⁻¹ • r • (z : E) = _
    rw [n, inv_smul_smul₀ pos.ne']
  rw [off f _ nz, d, n]

theorem continuous_extend : Continuous (extend f) := by
  have away : ContinuousOn (extend f) {x | x ≠ 0} := by
    rw [continuousOn_iff_continuous_domRestrict]
    let d (x : {x : E | x ≠ 0}) := direction x.val x.property
    have hd : Continuous d :=
      Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun x =>
        norm_ne_zero_iff.mpr x.property).smul continuous_subtype_val) _
    refine (continuous_subtype_val.norm.smul
      (continuous_subtype_val.comp (f.continuous.comp hd))).congr fun x => ?_
    exact (off f x.val x.property).symm
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst x
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun y hy => by simpa only [center, dist_zero_right, norm_extend] using hy⟩
  exact away.continuousAt (isOpen_ne.mem_nhds hx)

theorem inverse (x : E) : extend f.symm (extend f x) = x := by
  by_cases h : x ≠ 0
  · have atRadius (z : Surface E) :
        extend f.symm (extend f (‖x‖ • (z : E))) = ‖x‖ • (z : E) :=
      Transported.retract_ray E F (Surface E) (Surface F)
        (fun a => ‖x‖ • (a : E)) (fun b => ‖x‖ • (b : F))
        f f.symm (extend f) (extend f.symm) Eq Eq Eq
        (fun _ _ _ => Eq.trans) (fun _ _ => congrArg (extend f.symm))
        (fun _ _ => congrArg (fun z : Surface E => ‖x‖ • (z : E)))
        f.symm_apply_apply (fun a => ray f a _ (norm_nonneg x))
        (fun b => ray f.symm b _ (norm_nonneg x)) z
    simpa only [radial] using atRadius (direction x h)
  simp [not_ne_iff.mp h]

def ambient : E ≃ₜ F where
  toFun := extend f
  invFun := extend f.symm
  left_inv := inverse f
  right_inv := inverse f.symm
  continuous_toFun := continuous_extend f
  continuous_invFun := continuous_extend f.symm

theorem extension :
    ∃ H : E ≃ₜ F, (∀ x, ‖H x‖ = ‖x‖) ∧
      ∀ z : Surface E, ∀ r : ℝ, 0 ≤ r → H (r • (z : E)) = r • (f z : F) :=
  ⟨ambient f, norm_extend f, ray f⟩

end
end Poincare.Cone

/-- info: 'Poincare.Cone.extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Poincare.Cone.extension
