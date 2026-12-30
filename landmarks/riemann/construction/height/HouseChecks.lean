import HouseBounds
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Height
open NumberField

variable (K : Type) [Field K] [NumberField K]

/-- Without the integrality condition the unit ball contains 1, 1/2, 1/3, … . -/
theorem unbounded_denominators :
    Set.Infinite {x : K | ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 1} := by
  let seq (n : ℕ) : {x : K | ∀ σ : K →+* ℂ, ‖σ x‖ ≤ 1} :=
    ⟨((n.succ : K))⁻¹, by
      intro σ
      rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)⟩
  apply Set.infinite_coe_iff.mp
  apply Infinite.of_injective seq
  intro m n h
  have e : ((m.succ : K))⁻¹ = ((n.succ : K))⁻¹ := congrArg Subtype.val h
  exact Nat.succ.inj (Nat.cast_injective (inv_injective e))

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.small_multiple).isEmpty do
    throwError "Unexpected axiom in the transported Omega bound"
  for name in [``separate, ``finite_elements, ``clear, ``unbounded_denominators] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked house bounds, common denominators and the missing-integrality control"

end Quadratic.Level.Height
