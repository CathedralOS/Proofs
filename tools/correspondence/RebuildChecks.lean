import Rebuild

open Lean
namespace Control

theorem flip {X : Type u} {x y : X} (h : x = y) : y = x := h.symm

theorem reverseEq {X : Type v} {x y : X} (h : x = y) : y = x :=
  Eq.rec (motive := fun z _ => z = x) rfl h

theorem both {X : Type u} (x y z : X) (first : x = y) (second : y = z) : z = x :=
  (flip second).trans (flip first)

theorem unrelated (P : Prop) (h : P) : P := h

private def refuse (child newName : Name) (why : String) : CoreM Unit := do
  try
    Rebuild.theoremWith ``both child newName `Control.bad
  catch e =>
    let reason ← e.toMessageData.toString
    unless reason == why do throwError "expected {why}, got {reason}"
    return
  throwError "accepted invalid replacement for {child}"

run_meta do
  refuse ``flip ``unrelated "different theorem interface for Control.unrelated"
  refuse ``reverseEq ``flip "missing proof edge Control.both → Control.reverseEq"
  refuse ``flip ``flip "failed to replace Control.flip with Control.flip"
  Rebuild.theoremWith ``both ``flip ``reverseEq `Control.again

run_meta do
  let .thmInfo updated ← getConstInfo ``again | throwError "expected new theorem"
  let original ← getConstInfo ``both
  let calls := updated.value.getUsedConstantsAsSet
  unless updated.type == original.type && updated.all == [``again] &&
      calls.contains ``reverseEq && !calls.contains ``flip &&
      (← collectAxioms ``again).isEmpty do throwError "incorrect rebuilt theorem"
  IO.println "Rebuilt both calls with renamed universes and rejected three invalid edits."

end Control
