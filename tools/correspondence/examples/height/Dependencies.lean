open Lean in
run_meta do
  let edge (parent child : Name) : CoreM Unit := do
    let some body := (← getConstInfo parent).value? (allowOpaque := true)
      | throwError "missing proof of {parent}"
    unless body.getUsedConstantsAsSet.contains child do
      throwError "missing proof step from {parent} to {child}"
  for (bound, height, step) in [(``Authored.bound, ``Authored.height, ``Determinant.recover),
                               (``Restored.bound, ``Restored.height, ``Saved.recovered)] do
    edge bound height
    edge bound ``Inequality.Covolume.Valuations.lower
    edge bound ``Inequality.Covolume.completion_cost
    edge height step
    edge height ``Determinant.scaled
    edge height ``Determinant.change
    edge height ``Inequality.Covolume.Valuations.power
    edge height ``Inequality.Covolume.Valuations.multiply
  edge ``Inequality.Covolume.Valuations.lower ``Inequality.Covolume.Valuations.formula
  edge ``Inequality.Covolume.Valuations.formula ``Inequality.Covolume.Valuations.rational
  edge ``Inequality.Covolume.Valuations.formula ``Inequality.Covolume.rational_product

  for (a, b) in [(``Authored.height, ``Restored.height), (``Authored.bound, ``Restored.bound)] do
    unless (← getConstInfo a).type == (← getConstInfo b).type do
      throwError "different compiled statements for {a} and {b}"
  for name in [``Determinant.recover, ``Saved.recovered, ``Native.recovered] do
    unless (← collectAxioms name).isEmpty do throwError "axiom in {name}"
  for name in [``Authored.height, ``Restored.height, ``Authored.bound, ``Restored.bound,
               ``Determinant.single_loss_fails] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms in {name}: {axioms}"
    IO.println s!"verified {name}"
