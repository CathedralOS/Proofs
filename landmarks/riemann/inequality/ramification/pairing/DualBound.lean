import ArchSpace
import ConductorTrace
import RationalForms
import ShortSpan

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Module Submodule LinearMap.BilinForm
open scoped Classical InnerProductSpace

theorem arch_injective : Function.Injective (arch D) := by
  obtain ⟨σ, _⟩ := NumberField.exists_conjugate_one_le_norm (one_ne_zero : (1 : O D) ≠ 0)
  let t : Places D := { σ with commutes' := fun _ => by simp }
  intro v w eq
  funext i
  exact t.injective (congrArg (fun u : Coordinates D => u (t, i)) eq)

theorem ext_inner {a b : Space D}
    (h : ∀ v, inner ℝ (place D v) a = inner ℝ (place D v) b) : a = b := by
  have perp (u : Coordinates D) (hu : u ∈ Space D) :
      inner ℝ u ((a - b).val) = 0 := by
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      change inner ℝ (arch D v) (a.val - b.val) = 0
      rw [inner_sub_right, sub_eq_zero]
      exact h v
    | zero => exact inner_zero_left _
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
  have z := perp _ (a - b).property
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp z))

variable (X : Ambient D) (y : Space D)
    (hy : y ∈ dualSubmodule (innerₗ (Space D)) (lattice D X))

include hy in
theorem integral (v : Minimum.Vector D) (hv : Inside D X v) :
    ∃ k : ℤ, (k : ℝ) = inner ℝ (place D v) y := by
  obtain ⟨k, hk⟩ := Submodule.mem_one.mp (hy _ ⟨v, hv, rfl⟩)
  rw [real_inner_comm]
  exact ⟨k, by simpa using hk⟩

include hy in
theorem rational (v : Minimum.Vector D) :
    ∃ c : ℚ, (c : ℝ) = inner ℝ (place D v) y := by
  obtain ⟨n, pos, hv⟩ := clear D X v
  obtain ⟨k, hk⟩ := integral D X y hy _ hv
  change (k : ℝ) = inner ℝ (arch D (n • v)) y.val at hk
  change ∃ c : ℚ, (c : ℝ) = inner ℝ (arch D v) y.val
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_left] at hk
  refine ⟨k / (n : ℚ), ?_⟩
  rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hk, mul_div_cancel_left₀ _ (by positivity)]

include hy in
theorem realize : ∃ z, place D z = y ∧ Inside D X (FrameCost.conductor D • z) := by
  obtain ⟨f, hf⟩ := rational_form (arch D) y.val (rational D X y hy)
  obtain ⟨z, hz⟩ := represent (arch D) _ (arch_inner D) (arch_injective D) f
  refine ⟨z, ext_inner D (fun v => ?_), trace_test D X z (fun v hv => ?_)⟩
  · change inner ℝ (arch D v) (arch D z) = inner ℝ (arch D v) y.val
    rw [arch_inner, hz, hf]
  · obtain ⟨k, hk⟩ := integral D X y hy v hv
    refine ⟨k, Rat.cast_injective (α := ℝ) ?_⟩
    rw [hz, hf, Rat.cast_intCast]
    exact hk.symm

include hy in
theorem dual_bound (ne : y ≠ 0) : 1 / (FrameCost.conductor D : ℝ) ≤ ‖y‖ := by
  obtain ⟨z, rfl, hz⟩ := realize D X y hy
  have pos : 0 < (FrameCost.conductor D : ℝ) := by exact_mod_cast FrameCost.conductor_pos D
  have nz : FrameCost.conductor D • z ≠ 0 := by
    intro eq
    have h := congrArg (place D) eq
    rw [map_nsmul, map_zero, ← Nat.cast_smul_eq_nsmul ℝ] at h
    exact ne ((smul_eq_zero.mp h).resolve_left pos.ne')
  obtain ⟨σ, hs⟩ := lower D hz nz
  have bound := hs.trans (energy_le D _ σ)
  rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_eq_abs,
    abs_of_pos pos] at bound
  rw [div_le_iff₀ pos, mul_comm]
  change 1 ≤ (FrameCost.conductor D : ℝ) * ‖arch D z‖
  nlinarith [mul_nonneg pos.le (norm_nonneg (arch D z))]

end Inequality.Ramification.Pairing
end
