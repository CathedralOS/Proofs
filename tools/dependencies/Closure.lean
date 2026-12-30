import Lean.Environment
import Lean.Util.ForEachExpr
import Lean.Util.FoldConsts
import Lean.Data.Json

open Lean

/-- Count distinct Lean subexpressions within one type, value or recursor rule. -/
private def nodes (e : Expr) : IO Nat := do
  let n ← IO.mkRef 0
  e.forEach fun _ => n.modify (· + 1)
  n.get

private def kind : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .opaqueInfo _ => "opaque"
  | .thmInfo _ => "theorem"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

private def names (refs : NameSet) : Json :=
  toJson ((refs.toArray.map Name.toString).qsortOrd)

private def describe (mod : Name) (info : ConstantInfo) : IO NameSet := do
  let n := info.name
  let typeRefs := info.type.getUsedConstantsAsSet
  let mut values := (info.value? (allowOpaque := true)).toList
  let mut structureRefs : NameSet := {}
  match info with
  | .inductInfo i => structureRefs := .ofList (i.all ++ i.ctors)
  | .ctorInfo c => structureRefs := structureRefs.insert c.induct
  | .recInfo r =>
    structureRefs := .ofList (r.all ++ r.rules.map (·.ctor))
    values := r.rules.map (·.rhs)
  | _ => pure ()
  let mut bodyRefs : NameSet := {}
  let mut bodyNodes := 0
  for value in values do
    bodyNodes := bodyNodes + (← nodes value)
    bodyRefs := bodyRefs ++ value.getUsedConstantsAsSet
  IO.println <| (Json.mkObj [
    ("name", toJson n.toString), ("module", toJson mod.toString),
    ("kind", toJson (kind info)), ("type_nodes", toJson (← nodes info.type)),
    ("body_nodes", toJson bodyNodes), ("type_refs", names typeRefs),
    ("body_refs", names bodyRefs), ("structure_refs", names structureRefs)
  ]).compress
  return typeRefs ++ bodyRefs ++ structureRefs

/-- Measure one non-module file directly, without mapping its import closure. -/
private def localDeclarations (file : System.FilePath) (mod : Name) : IO Unit := do
  let parts ← readModuleDataParts #[file]
  let some (data, _) := parts.back? | throw <| IO.userError "empty .olean"
  if data.isModule then throw <| IO.userError "expected a standalone non-module source"
  for info in data.constants do
    let _ ← describe mod info

/-- Emit each reachable declaration once. Types and values have separate edges.
    Structural edges include mutual inductive families and their constructors. -/
private def walk (env : Environment) (roots : Array Name) : IO Unit := do
  let mut queue := roots
  let mut seen : NameSet := {}
  while let some n := queue.back? do
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    let mod := env.header.moduleNames[idx.toNat]!
    for used in ← describe mod info do
      if !seen.contains used then queue := queue.push used

def main (args : List String) : IO Unit := do
  let dir :: mod :: roots := args | throw <| IO.userError "expected directory, module and roots"
  if roots.isEmpty then throw <| IO.userError "expected at least one declaration"
  if let "--local" :: others := roots then
    for name in mod :: others do
      localDeclarations (System.FilePath.mk dir / (name ++ ".olean")) name.toName
    return
  initSearchPath (← findSysroot) [dir]
  let env ← importModules #[{ module := mod.toName }] {} (level := .private)
  walk env (roots.toArray.map String.toName)
