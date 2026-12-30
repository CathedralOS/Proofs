import IntegralGenerators
import LocalCost
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

open Frames

/-- If the inverse is already integral, there can be no nonintegral frame
    coordinates. A redundant denominator must give the same answer. -/
theorem unit_test {X : Ambient D} {Y : Frame D} (inside : Inside D X Y)
    (clear : ClearsInverse D X Y 1) : fiber D X Y = Set.range (liftValues D) := by
  apply Set.Subset.antisymm _ (lower_inclusion D inside)
  intro u hu
  have h : (denominator D 1).val • u ∈ Set.range (liftValues D) := upper_inclusion D clear hu
  simpa [denominator] using h

/-- A numerator rejected by the finite equation cannot be repaired
    by changing the witness of integrality. -/
theorem reject {X : Ambient D} {Y : Frame D} (inside : Inside D X Y)
    {r : ℕ} (pos : 0 < r) {u : Raw D} {a : Values D}
    (num : (denominator D r).val • u = liftValues D a)
    (bad : residueMatrix D (denominator D r) inside *ᵥ residueVector D (denominator D r) a ≠ 0) :
    u ∉ fiber D X Y :=
  fun member => bad ((numerator_test D inside pos num).mp member)

open Lean

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``latticeQuotient false mods
  for n in [``profile_onto, ``profile_kernel, ``read_combination, ``numerator_value,
      ``test_read, ``gauge_iff, ``test_representatives, ``transport_at, ``at_point,
      ``upper_inclusion, ``residual_iff, ``integral_fraction, ``diagonal_surjective,
      ``backward_forward, ``clear_inverse, ``Pairing.improved_frames] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in [``latticeQuotient, ``profile_add, ``finite_index, ``inclusion_iff, ``same_residue,
      ``realize_residue, ``unit_test, ``reject] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified residue tests, the lattice quotient and the finite inclusion criterion"

end Inequality.Ramification.Localize
end
