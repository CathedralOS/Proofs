import FrameForms
import EntryHeight
import TwistedNorm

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

open Frames Levels
open scoped Classical

variable {B : ℝ} (frames : ShortBases D B)
    [Fintype (standardLevel D hl).Points]

theorem generator_value (p : Slot D hl) (c : Point D hl) (i : Fin (Fintype.card (Index D))) :
    (generator D hl frames p).val c.out i =
      if c = p.1 then
        sourceScale D (Symmetric.enumerate D i) * action D (frame D hl frames c).val (Symmetric.enumerate D i) p.2
      else 0 := by
  rw [generator_at]
  change sourceScale D (Symmetric.enumerate D i) *
    (∑ t, action D (frame D hl frames c).val (Symmetric.enumerate D i) t *
      (Pi.single p 1 : Slot D hl → ℂ) (c, t)) = _
  rw [sum_eq_single_of_mem p.2 (mem_univ _)]
  · by_cases h : c = p.1
    · subst c
      simp
    · have ne : (c, p.2) ≠ p := fun eq => h (congrArg Prod.fst eq)
      simp [h, Pi.single_eq_of_ne ne]
  · intro t _ ne
    have off : (c, t) ≠ p := fun eq => ne (congrArg Prod.snd eq)
    simp [Pi.single_eq_of_ne off]

theorem mass_eq (p : Slot D hl) (σ : ℂ ≃+* ℂ) :
    ‖twisted D hl σ (generator D hl frames p)‖ ^ 2 =
      ∑ s, (multiplicity D s : ℝ) * ‖σ (action D (frame D hl frames p.1).val s p.2)‖ ^ 2 := by
  rw [twisted_sq, sum_eq_single_of_mem p.1 (mem_univ _)]
  · unfold mass
    apply Fintype.sum_equiv (Symmetric.enumerate D)
    intro i
    rw [Function.comp_apply, generator_value, ite_eq_left rfl,
      map_mul, norm_mul, mul_pow, conjugate_scale]
  · intro c _ ne
    unfold mass
    exact sum_eq_zero fun i _ => by simp [generator_value, ne]

theorem height (width_le : (width D : ℝ) ≤ B) (p : Slot D hl) (σ : ℂ ≃+* ℂ) :
    ‖twisted D hl σ (generator D hl frames p)‖ ^ 2 ≤ (B ^ 5) ^ totalDegree D := by
  rw [mass_eq]
  exact column_bound D width_le _ (frame_small D hl frames p.1) σ p.2

end Inequality.Ramification.Localize
end
