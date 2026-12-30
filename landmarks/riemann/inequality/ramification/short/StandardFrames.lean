import ShortRadius
import DualBound

noncomputable section
namespace Inequality.Ramification.Pairing
open New Quadratic.Level Quadratic.Level.Finite
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

include hl

theorem improved_frames : Frames.ShortBases D (improvedRadius D) :=
  short_improved D hl (dual_bound D)

theorem frames : Frames.ShortBases D (FrameCost.radius D) :=
  short_bases D hl (dual_bound D)

end Inequality.Ramification.Pairing
end
