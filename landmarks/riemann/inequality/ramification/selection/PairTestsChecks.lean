import PairTests
import LargestFamily
import Lean.Util.CollectAxioms

namespace Inequality.Adic
open Lean Metrics.Tower.Auxiliary

private def reaches (root target : Name) : Elab.Command.CommandElabM Bool := do
  let env ← getEnv
  let mut pending := #[root]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if name == target then return true
    if seen.contains name then continue
    seen := seen.insert name
    let some idx := env.getModuleIdxFor? name | continue
    unless #[`SelectedPlaces, `LargestFamily, `PairTests].contains env.header.moduleNames[idx.toNat]!
      do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  return false

run_cmd do
  for n in #[``Transported.opposite_test, ``Transported.largest_family] do
    unless (← collectAxioms n).isEmpty do throwError "Unexpected axiom in {n}"
  for n in #[``Family.largest, ``one_fails, ``Pairing.selectedTwists,
      ``Estimates.selectedBounds, ``membership, ``Metrics.Tower.Auxiliary.count, ``pairTests] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axioms}"
  for (n, used) in [(``Family.largest, ``Transported.largest_family),
      (``Family.largest, ``Transported.opposite_test),
      (``Pairing.selectedTwists, ``Transported.opposite_test),
      (``Estimates.selectedBounds, ``Pairing.selectedTwists),
      (``pairTests, ``membership), (``membership, ``Metrics.Tower.probe_iff)] do
    unless ← reaches n used do
      throwError "Missing proof path from {n} to {used}"
  logInfo "Verified both sides of the selected lattice and finite gauge tests"

end Inequality.Adic
