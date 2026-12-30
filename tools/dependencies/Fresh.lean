import Lean.Util.Path

/-!
Before a flat Lean replay, check module names using Lean's own import
resolver. A local module can silently replace an input of another imported
module when the new evidence directory is prepended to LEAN_PATH.
-/
open Lean System

def main (modules : List String) : IO Unit := do
  if modules.isEmpty then
    throw <| IO.userError "Supply the flat module names to compile"
  initSearchPath (← findSysroot)
  let paths ← searchPathRef.get
  let mut checked := #[]
  for name in modules do
    if name.isEmpty || name.any (fun c => c == '.' || c == '/' || c == '\\') then
      throw <| IO.userError s!"Expected a single module name, got '{name}'"
    if checked.contains name then
      throw <| IO.userError s!"Repeated module {name}"
    let mod := Name.mkSimple name
    if let some root ← paths.findRootWithExt "olean" mod then
      throw <| IO.userError s!"Module {name} would shadow an import from {root}"
    checked := checked.push name
  IO.println s!"Checked {checked.size} fresh module names"
