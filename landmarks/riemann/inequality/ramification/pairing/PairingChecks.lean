import ArchDimension
import DualBound
import LocalCost
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Quadratic.Level.Adjoint
open Definite Denominators Matrix Minimum
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- Testing only zero would let this vector through. No moved lattice admits a half-coordinate vector. -/
theorem reject_half (X : Ambient D) (i : Fin (width D)) :
    ¬ Inside D X (Pi.single i (2 : E D)⁻¹) := by
  intro h
  have nz : (Pi.single i (2 : E D)⁻¹ : Minimum.Vector D) ≠ 0 := by
    intro bad
    have eq := congrFun bad i
    simp at eq
  obtain ⟨σ, hs⟩ := lower D h nz
  unfold energy at hs
  rw [Finset.sum_eq_single i] at hs
  · have two : σ 2 = 2 := by rw [map_ofNat]
    norm_num [two] at hs
  · intro j _ ne
    simp [Pi.single_eq_of_ne ne]
  · simp

open Lean

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``dual_bound false mods
  for name in #[``realize, ``trace_test, ``self_dual, ``approximate, ``near_inside, ``test_entry,
      ``represent, ``rational_form, ``ext_inner, ``clear, ``arch_inner, ``energy_le, ``Minimum.lower,
      ``FrameCost.conductor_mem] do
    unless used.contains name do throwError "Missing dependency {name}"
  for name in #[``dual_bound, ``dimension, ``coordinate_le, ``reject_half] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Verified Hermitian self-duality and the trace-dual norm bound"

end Inequality.Ramification.Pairing
end
