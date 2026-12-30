import UnitaryScalar
import SeparateGroups
import AdeleConjugation

noncomputable section
namespace Inequality.Ramification.Definite
open New Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (Quadratic.fields cutoff))

/-- The standard definite group over the concrete tower. -/
def standard : FiniteGroup D (Ambient D) :=
  group D (fun x => (star_embed D x).symm)

theorem supported : (standard D).Contains :=
  contains D (fun x => (star_embed D x).symm) (fun x => (star_insert D x).symm)

theorem strict (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D) :
    (standard D).level < (standard D).chosen ∧ (standard D).chosen < ⊤ :=
  ⟨(standard D).strict hl (supported D), proper D (fun x => (star_embed D x).symm) hl⟩

end Inequality.Ramification.Definite
end
