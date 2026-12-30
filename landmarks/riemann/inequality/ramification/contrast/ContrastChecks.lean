import FormBasis
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Contrast
open Lean
open scoped Classical

/-- Simply zeroing the omitted entries would not give a basis. -/
theorem singleton_fails :
    ¬ Balanced (U := fun _ : Unit => ℤˣ)
      (fun x => if x () = -1 then (1 : ℂ) else 0) := by
  intro h
  have bad := h 1 ()
  simp at bad

/-- A one-element unit group contributes no surviving coordinate. -/
theorem no_interior : IsEmpty (Interior (fun _ : Unit => Unit)) := by
  constructor
  intro x
  exact (x ()).property (Subsingleton.elim _ _)

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``source false mods
  for n in [``Transported.pivot, ``omitted, ``determine, ``unique, ``restricted, ``fraction,
      ``actual_norm, ``full_norm, ``axis, ``sample, ``cost, ``inside, ``size, ``Grid.finite,
      ``Symmetric.source_mass, ``Transported.intertwine] do
    unless used.contains n do throwError "No body path to {n}"
  unless (← collectAxioms ``Transported.pivot).isEmpty do
    throwError "Expected an axiom-free Omega proof"
  for n in [``source, ``stable, ``bound, ``singleton_fails, ``no_interior] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified simultaneous restriction, exact dimension, norm, integral coordinates and controls"

end Inequality.Ramification.Contrast
