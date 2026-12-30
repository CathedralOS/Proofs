import AlexanderCone
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Poincare.Cone
open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem shell (f : Surface Space ≃ₜ Surface Space) :
    ∃ H : Space ≃ₜ Space, (∀ x, ‖H x‖ = ‖x‖) ∧
      ∀ (z : Surface Space) (r : ℝ), r ∈ Icc (1 / 2 : ℝ) (3 / 2) →
        H (r • (z : Space)) = r • (f z : Space) := by
  obtain ⟨H, hr, h⟩ := extension f
  exact ⟨H, hr, fun z r mem => h z r (le_trans (by norm_num) mem.1)⟩

/-- info: 'Poincare.Cone.shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shell

end Poincare.Cone
