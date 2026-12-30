import Lean

/-! Replay a compiled theorem with one direct dependency replaced. -/
namespace Rebuild
open Lean

private def theoremInfo (name : Name) : CoreM TheoremVal := do
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem for {name}"
  return info

/-- Require the same statement up to renaming universe parameters. Rewrite
every direct use of the old theorem, preserving its universe arguments.
The caller checks the provenance and axiom closure of the new proof. -/
def theoremWith (parent child replacement fresh : Name) : CoreM Unit := do
  let proof ← theoremInfo parent
  let before ← theoremInfo child
  let after ← theoremInfo replacement
  let levels := before.levelParams.map mkLevelParam
  unless levels.length == after.levelParams.length &&
      before.type == after.type.instantiateLevelParams after.levelParams levels do
    throwError "different theorem interface for {replacement}"
  let updated := proof.value.replace fun e =>
    if e.isConstOf child then some (.const replacement e.constLevels!) else none
  let used := updated.getUsedConstantsAsSet
  unless proof.value.getUsedConstantsAsSet.contains child do
    throwError "missing proof edge {parent} → {child}"
  if used.contains child || !used.contains replacement then
    throwError "failed to replace {child} with {replacement}"
  addDecl (.thmDecl {
    name := fresh, levelParams := proof.levelParams, type := proof.type, value := updated })

end Rebuild
