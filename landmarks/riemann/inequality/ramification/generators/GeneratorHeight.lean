import RawForms
import TwistedNorm

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

open Levels
open scoped Classical

variable [Fintype (standardLevel D hl).Points]
    {r : ℕ} (R : Representatives (standard D) hl (r : O D))

theorem height_eq (p : Slot D hl) (σ : ℂ ≃+* ℂ) :
    ‖twisted D hl σ (generator D hl R p)‖ ^ 2 =
      ((r : ℝ) ^ totalDegree D) ^ 2 * multiplicity D p.2 := by
  rw [section_sq D hl σ _ R, sum_eq_single_of_mem p.1 (mem_univ _)]
  · rw [mass, sum_eq_single_of_mem ((enumerate D).symm p.2) (mem_univ _)]
    · simp only [Function.comp_apply, generator, map_smul, Pi.smul_apply,
        atom_at, smul_eq_mul]
      change ‖σ ((r : ℂ) ^ totalDegree D * (sourceScale D (enumerate D ((enumerate D).symm p.2)) *
        (Pi.single p 1 : Slot D hl → ℂ) (p.1, enumerate D ((enumerate D).symm p.2))))‖ ^ 2 = _
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Pi.single_eq_same, mul_one,
        map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast,
        mul_pow, conjugate_scale]
    · intro i _ ne
      have off : (p.1, enumerate D i) ≠ p := fun h =>
        ne ((enumerate D).eq_symm_apply.mpr (congrArg Prod.snd h))
      simp [generator, atom_at, normalized, Pi.single_eq_of_ne off]
  · intro c _ ne
    rw [mass]
    apply sum_eq_zero
    intro i _
    have off : (c, enumerate D i) ≠ p := fun h => ne (congrArg Prod.fst h)
    simp [generator, atom_at, normalized, Pi.single_eq_of_ne off]

theorem height_le (p : Slot D hl) (σ : ℂ ≃+* ℂ) :
    ‖twisted D hl σ (generator D hl R p)‖ ^ 2 ≤
      ((r : ℝ) ^ 2 * width D) ^ totalDegree D := by
  rw [height_eq, mul_pow, pow_right_comm (r : ℝ) 2]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count_bound D p.2) (sq_nonneg _)

end Inequality.Ramification.Symmetric
end
