import RationalPoints
import StrictLevels

noncomputable section
namespace Inequality.Ramification.Definite
open New Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- Minus the identity gives a nonidentity rational point. -/
theorem minus_one (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    ∃ x : Rational D, x ≠ 1 := by
  let i : Fin (width D) := ⟨0, width_pos D hl⟩
  let x : Rational D := ⟨-1, Matrix.mem_unitaryGroup_iff.mpr (by simp)⟩
  refine ⟨x, fun e => ?_⟩
  have eq := congrArg (fun g : Rational D => g.val i i) e
  change (-1 : Mat D (E D)) i i = (1 : Mat D (E D)) i i at eq
  simp only [Matrix.neg_apply, Matrix.one_apply_eq] at eq
  norm_num at eq

variable [StarRing (A D)] (conj : ∀ x, embed D (Star.star x) = Star.star (embed D x))

theorem proper (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    (group D conj).chosen < ⊤ := by
  obtain ⟨x, ne⟩ := minus_one D hl
  exact (group D conj).proper hl (includePoints D conj x) ⟨x, rfl⟩
    (fun h => ne (injective D conj (h.trans (map_one _).symm)))

end Inequality.Ramification.Definite
end
