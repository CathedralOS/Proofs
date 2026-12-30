import LocalGauge
import FrameHeight

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Frames
open scoped Classical

theorem integral_product {Y Z : Mat D (A D)} (hY : Integral Y) (hZ : Integral Z) :
    Integral (Y * Z) := by
  intro i j
  rw [Matrix.mul_apply]
  exact (integers (E D)).sum_mem fun k _ =>
    (integers (E D)).mul_mem (hY i k) (hZ k j)

theorem chosen_integral {Y : Ambient D} (h : Y ∈ (standard D).chosen) : Integral Y.val := by
  intro i j
  have v := chosen_clear D h i j
  change embed D ((1 : ℕ) : E D) * Y.val i j ∈ integers (E D) at v
  simpa using v

include hl in
theorem transport_inside (g : (standard D).rational) (k : (standard D).level)
    {X : Ambient D} {Y : Frame D} (inside : Inside D X Y) :
    Integral (((g.val * X * k.val)⁻¹).val *
      ((standard D).matrices g * Y.val).map (embed D)) := by
  have eq : (g.val * X * k.val)⁻¹ * g.val = k.val⁻¹ * X⁻¹ := by
    simp [_root_.mul_inv_rev, mul_assoc]
  have cancel : ((g.val * X * k.val)⁻¹).val * g.val.val =
      (k.val⁻¹).val * (X⁻¹).val := congrArg Subtype.val eq
  have diag : g.val.val = ((standard D).matrices g).map (embed D) := (standard D).rational_map g
  rw [Matrix.map_mul, ← diag, ← Matrix.mul_assoc, cancel, Matrix.mul_assoc]
  exact integral_product D
    (chosen_integral D ((standard D).chosen.inv_mem ((standardLevel D hl).small k.property)))
    inside

theorem integral_column {X : Ambient D} {Y : Mat D (E D)}
    (inside : Integral ((X⁻¹).val * Y.map (embed D))) (t : BasisIndex D) (w : Place D) :
    IntegralAt D X (fun s => arithmeticSchur D Y s t) w := by
  intro s
  have h := local_integral D w inside s t
  rw [local_mul, local_field, Matrix.mul_apply] at h
  exact h

variable {B : ℝ} (frames : ShortBases D B) [Fintype (standardLevel D hl).Points]

theorem gauge_generator (p : Slot D hl) : GaugeIntegral D hl (generator D hl frames p) := by
  intro X
  let L := standardLevel D hl
  let c := L.point X
  let g : (standard D).rational := L.multiplier X
  let Y := frame D hl frames c
  rw [L.recover (sourceAction D) _ X]
  by_cases same : c = p.1
  · have here : (generator D hl frames p).val c.out =
        normalized D (fun s => action D Y.val s p.2) :=
      funext fun i => (generator_value D hl frames p c i).trans (ite_eq_left same)
    refine ⟨fun s => arithmeticSchur D ((standard D).matrices g * Y.val) s p.2, ?_, ?_⟩
    · rw [here]
      refine (normalized_action D g (fun s => action D Y.val s p.2)).symm.trans ?_
      rw [← arithmetic_embedding D hl g]
      have col : (fun s => action D ((standard D).matrices g * Y.val) s p.2) =
          action D ((standard D).matrices g) *ᵥ (fun s => action D Y.val s p.2) := by
        rw [action_mul]
        rfl
      exact congrArg (normalized D) col.symm
    · obtain ⟨k, eq⟩ := L.factor X
      have inside := transport_inside D hl g k (frame_inside D hl frames c)
      change X = g.val * c.out * k.val at eq
      rw [← eq] at inside
      exact integral_column D inside p.2
  · have here : (generator D hl frames p).val c.out = 0 :=
      funext fun i => (generator_value D hl frames p c i).trans (ite_eq_right same)
    refine ⟨0, ?_, ?_⟩
    · rw [here]
      simp
    · intro w s
      simp [Matrix.mulVec, dotProduct]

end Inequality.Ramification.Localize
end
