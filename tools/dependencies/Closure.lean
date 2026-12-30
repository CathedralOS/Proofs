import Lean.Replay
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

private structure Counts where
  types : Nat := 0
  bodies : Nat := 0
  axioms : NameSet := {}

private def describe (mod : Name) (info : ConstantInfo) (counts : Option (IO.Ref Counts) := none) :
    IO NameSet := do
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
  let typeNodes ← nodes info.type
  match counts with
  | none =>
    IO.println <| (Json.mkObj [
      ("name", toJson n.toString), ("module", toJson mod.toString),
      ("kind", toJson (kind info)), ("type_nodes", toJson typeNodes),
      ("body_nodes", toJson bodyNodes), ("type_refs", names typeRefs),
      ("body_refs", names bodyRefs), ("structure_refs", names structureRefs)
    ]).compress
  | some totals =>
    totals.modify fun c => {
      types := c.types + typeNodes
      bodies := c.bodies + bodyNodes
      axioms := if info matches .axiomInfo _ then c.axioms.insert n else c.axioms }
  return typeRefs ++ bodyRefs ++ structureRefs

/-- Read one non-module file directly, without mapping its import closure. -/
private def localConstants (file : System.FilePath) : IO (Array ConstantInfo) := do
  let parts ← readModuleDataParts #[file]
  let some (data, _) := parts.back? | throw <| IO.userError "empty .olean"
  if data.isModule then throw <| IO.userError "expected a standalone non-module source"
  return data.constants

private def localDeclarations (file : System.FilePath) (mod : Name) : IO Unit := do
  for info in ← localConstants file do
    let _ ← describe mod info

/-- Emit each reachable declaration once. Types and values have separate edges.
    Structural edges include mutual inductive families and their constructors. -/
private def walk (env : Environment) (roots : Array Name) (emit : Bool) : IO (NameSet × Counts) := do
  -- Lean 4.35 computes this array by mapping every imported module.
  let moduleNames := env.header.moduleNames
  let mut queue := roots
  let counts ← IO.mkRef ({} : Counts)
  let mut seen : NameSet := {}
  while let some n := queue.back? do
    queue := queue.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throw <| IO.userError s!"missing declaration {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"no module for {n}"
    let mod := moduleNames[idx.toNat]!
    for used in ← describe mod info (if emit then none else some counts) do
      if !seen.contains used then queue := queue.push used
  return (seen, ← counts.get)

private def summary (env : Environment) (root : Name) : IO (NameSet × Json) := do
  let (seen, counts) ← walk env #[root] false
  if seen.contains `sorryAx then throw <| IO.userError s!"{root} depends on sorryAx"
  let result := Json.mkObj [
    ("root", toJson root.toString), ("declarations", toJson seen.toArray.size),
    ("type_nodes", toJson counts.types), ("body_nodes", toJson counts.bodies),
    ("total_nodes", toJson (counts.types + counts.bodies)), ("axioms", names counts.axioms)]
  return (seen, result)

/-- Shortest references through values only, independent of the module
    lists used by local path checks. The queue shares reversed path tails. -/
private def bodyPaths (env : Environment) (root scope : Name) :
    IO (NameSet × Array (String × Json)) := do
  let mut queue := #[[root]]
  let mut seen : NameSet := ({} : NameSet).insert root
  let mut matched : NameSet := {}
  let mut paths := #[]
  let mut next := 0
  while h : next < queue.size do
    let path := queue[next]
    next := next + 1
    let some name := path.head? | throw <| IO.userError "empty proof path"
    let some info := env.find? name | throw <| IO.userError s!"missing declaration {name}"
    if scope.isPrefixOf name && name != root then
      matched := matched.insert name
      paths := paths.push (name.toString, toJson (path.reverse.map Name.toString))
    if let some value := info.value? (allowOpaque := true) then
      for used in value.getUsedConstants do
        unless seen.contains used do
          seen := seen.insert used
          queue := queue.push (used :: path)
  return (matched, paths.qsort (fun a b => a.1 < b.1))

/-- Compare with a sorted local list. Other references under the same
    prefix, such as those in a theorem statement only, are reported apart. -/
private def audit (env : Environment) (root scope : Name) (file : System.FilePath) : IO Json := do
  let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"expected theorem {root}"
  if scope.isAnonymous then throw <| IO.userError "empty namespace"
  let (all, report) ← summary env root
  let (found, paths) ← bodyPaths env root scope
  let actual := String.join (paths.toList.map fun p => p.1 ++ "\n")
  unless actual == (← IO.FS.readFile file) do
    throw <| IO.userError s!"body dependency mismatch for {root}, found\n{actual}"
  let mut other : NameSet := {}
  for n in all do
    if scope.isPrefixOf n && n != root && !found.contains n then other := other.insert n
  return Json.mkObj [("graph", report), ("namespace", toJson scope.toString),
    ("body_paths", Json.mkObj paths.toList), ("other_dependencies", names other)]

private def sameStatement (left right : TheoremVal) : IO Unit := do
  unless left.levelParams.length == right.levelParams.length &&
      left.type == right.type.instantiateLevelParams right.levelParams (left.levelParams.map Level.param) do
    throw <| IO.userError "different theorem statements"

/-- Count the same statements inside a fixed selection of non-module files.
    References outside the selection are boundaries, including imported axioms. -/
private def within (dir : System.FilePath) (first : String) (args : List String) : IO Json := do
  let scope :: rest := args | throw <| IO.userError "expected a namespace"
  let modules := first :: rest.takeWhile (· != "--")
  let "--" :: roots := rest.dropWhile (· != "--") | throw <| IO.userError "missing -- before roots"
  if roots.length < 2 || scope.toName.isAnonymous then
    throw <| IO.userError "expected a namespace and at least two theorem roots"
  let mut index : NameMap ConstantInfo := {}
  for mod in modules do
    for info in ← localConstants (dir / (mod ++ ".olean")) do
      if index.contains info.name then throw <| IO.userError s!"repeated declaration {info.name}"
      index := index.insert info.name info

  let mut baseline : Option TheoremVal := none
  let mut results := #[]
  for root in roots do
    let some (.thmInfo info) := index.find? root.toName | throw <| IO.userError s!"expected theorem {root}"
    if let some reference := baseline then sameStatement reference info
    else baseline := some info
    let counts ← IO.mkRef ({} : Counts)
    let mut seen : NameSet := {}
    let mut bodies : NameSet := {}
    -- Visit proof references first. Then count the closure including
    -- declaration types and structural references, counting each declaration once.
    for bodyOnly in [true, false] do
      let mut queue := #[root.toName]
      seen := {}
      while let some n := queue.back? do
        queue := queue.pop
        if seen.contains n then continue
        let some entry := index.find? n | continue
        seen := seen.insert n
        if bodyOnly then
          if scope.toName.isPrefixOf n && n != root.toName then bodies := bodies.insert n
          if let some value := entry.value? (allowOpaque := true) then
            queue := queue ++ value.getUsedConstants
        else
          for used in ← describe .anonymous entry (some counts) do
            unless seen.contains used do queue := queue.push used
    let tally ← counts.get
    results := results.push <| Json.mkObj [
      ("root", toJson root), ("declarations", toJson seen.toArray.size),
      ("type_nodes", toJson tally.types), ("body_nodes", toJson tally.bodies),
      ("total_nodes", toJson (tally.types + tally.bodies)), ("body_references", names bodies)]
  return Json.mkObj [("modules", toJson modules), ("namespace", toJson scope), ("results", toJson results)]

private def comparison (env : Environment) (a b : Name) : IO (NameSet × NameSet × Json) := do
  let some (.thmInfo left) := env.find? a | throw <| IO.userError s!"expected theorem {a}"
  let some (.thmInfo right) := env.find? b | throw <| IO.userError s!"expected theorem {b}"
  sameStatement left right
  let (before, first) ← summary env a
  let (after, second) ← summary env b
  let shared := (before.toArray.filter after.contains).size
  return (before, after, Json.mkObj [("before", first), ("after", second),
    ("shared_declarations", toJson shared)])

/-- Check the measured dependencies against a previously checked kernel.
    Axiom signatures come from the toolchain outside LEAN_PATH. -/
private def replayBlock (env reference : Environment) (base : Kernel.Environment)
    (seen : NameSet) (label : String) : IO Kernel.Environment := do
  let mut table : Std.HashMap Name ConstantInfo := {}
  for name in seen do
    let some info := env.find? name | throw <| IO.userError s!"missing declaration {name}"
    if info.isUnsafe || info.isPartial then
      throw <| IO.userError s!"cannot replay unsafe or partial declaration {name}"
    if let .axiomInfo ax := info then
      unless [`propext, `Quot.sound, `Classical.choice].contains name do
        throw <| IO.userError s!"unexpected axiom {name}"
      let some (.axiomInfo expected) := reference.find? name
        | throw <| IO.userError s!"missing reference axiom {name}"
      unless ax.levelParams == expected.levelParams && ax.type == expected.type do
        throw <| IO.userError s!"wrong axiom signature {name}"
    table := table.insert name info
  let start ← IO.monoMsNow
  let checked ← base.replay table
  let elapsed := (← IO.monoMsNow) - start
  for (name, info) in table do
    let some result := checked.find? name | throw <| IO.userError s!"skipped {name}"
    unless kind result == kind info && result.levelParams == info.levelParams && result.type == info.type do
      throw <| IO.userError s!"changed declaration {name}"
  IO.eprintln s!"kernel replay of {table.size} declarations for {label} took {elapsed} ms"
  return checked

/-- Both proofs see the same checked prefix, never each other's exclusive
    declarations. The intersection of two dependency closures is closed. -/
private def replay (env reference : Environment) (roots : List String) : IO Json := do
  let base := (← mkEmptyEnvironment).toKernelEnv
  let check := replayBlock env reference
  match roots with
  | ["--replay", name] =>
    let root := name.toName
    let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"expected theorem {root}"
    let (seen, report) ← summary env root
    discard <| check base seen name
    return report
  | ["--replay-pair", left, right] =>
    let (before, after, report) ← comparison env left.toName right.toName
    let mut shared : NameSet := {}
    let mut first : NameSet := {}
    let mut second : NameSet := {}
    for name in before do
      if after.contains name then shared := shared.insert name
      else first := first.insert name
    for name in after do
      unless before.contains name do second := second.insert name
    let common ← check base shared "shared dependencies"
    discard <| check common first left
    discard <| check common second right
    return report
  | _ => throw <| IO.userError "expected --replay THEOREM or --replay-pair FIRST SECOND"

/-!
How much of this graph can replacing one theorem possibly remove?
Keep its statement. Follow every other edge as usual. No declaration
is modified in Lean and this calculation produces no proof.
-/
private structure Entry where
  refs : Array Nat
  cost : Nat
  body : Nat
  deriving Inhabited

private structure Graph where
  entries : Array Entry
  index : NameMap Nat
  total : Nat

private def graph (env : Environment) (root : Name) : IO Graph := do
  let mut queue := #[root]
  let mut index : NameMap Nat := ({} : NameMap Nat).insert root 0
  let mut entries := #[]
  let mut total := 0
  while entries.size < queue.size do
    let name := queue[entries.size]!
    if name == `sorryAx then throw <| IO.userError s!"{root} depends on sorryAx"
    let some info := env.find? name | throw <| IO.userError s!"missing declaration {name}"
    let counter ← IO.mkRef ({} : Counts)
    let mut refs := #[]
    for used in ← describe .anonymous info (some counter) do
      if let some i := index.find? used then
        refs := refs.push i
      else
        refs := refs.push queue.size
        index := index.insert used queue.size
        queue := queue.push used
    let counts ← counter.get
    let cost := counts.types + counts.bodies
    entries := entries.push (⟨refs, cost, counts.bodies⟩ : Entry)
    total := total + cost
  return ⟨entries, index, total⟩

private def exclusiveCost (g : Graph) (candidate : TheoremVal) : IO Json := do
  let some target := g.index.find? candidate.name
    | throw <| IO.userError s!"unreachable theorem {candidate.name}"
  let mut statement := #[]
  for name in candidate.type.getUsedConstants do
    let some i := g.index.find? name | throw <| IO.userError s!"missing type reference {name}"
    statement := statement.push i
  let mut seen := Array.replicate g.entries.size false
  let mut pending := #[0]
  let mut retained := 0
  let mut count := 0
  while let some i := pending.back? do
    pending := pending.pop
    if seen[i]! then continue
    seen := seen.set! i true
    count := count + 1
    let entry := g.entries[i]!
    retained := retained + entry.cost
    for j in (if i == target then statement else entry.refs) do
      unless seen[j]! do pending := pending.push j
  let body := g.entries[target]!.body
  return Json.mkObj [("theorem", toJson candidate.name.toString), ("body_nodes", toJson body),
    ("exclusive_declarations", toJson (g.entries.size - count)),
    ("exclusive_nodes", toJson (g.total - retained)),
    ("upper_bound", toJson (g.total - retained + body))]

private def opportunities (env : Environment) (root : Name) (names : List String) : IO Json := do
  let some (.thmInfo _) := env.find? root | throw <| IO.userError s!"expected theorem {root}"
  if names.isEmpty then throw <| IO.userError "expected at least one candidate theorem"
  let g ← graph env root
  let mut costs := #[]
  for name in names do
    let some (.thmInfo candidate) := env.find? name.toName | throw <| IO.userError s!"expected theorem {name}"
    costs := costs.push (← exclusiveCost g candidate)
  return Json.mkObj [("root", toJson root.toString), ("total_nodes", toJson g.total),
    ("declarations", toJson g.entries.size), ("candidates", toJson costs)]

def main (args : List String) : IO Unit := do
  let dir :: mod :: roots := args | throw <| IO.userError "expected directory, module and roots"
  if roots.isEmpty then throw <| IO.userError "expected at least one declaration"
  if let "--within" :: rest := roots then
    return ← IO.println (← within dir mod rest).pretty
  if let "--local" :: others := roots then
    for name in mod :: others do
      localDeclarations (System.FilePath.mk dir / (name ++ ".olean")) name.toName
    return
  if roots.head? == some "--replay" || roots.head? == some "--replay-pair" then
    let sysroot ← findSysroot
    searchPathRef.set (← getBuiltinSearchPath sysroot)
    let reference ← importModules #[{ module := `Init }] {} (level := .private)
    initSearchPath sysroot [dir]
    let env ← importModules #[{ module := mod.toName }] {} (level := .private)
    return ← IO.println (← replay env reference roots).pretty
  initSearchPath (← findSysroot) [dir]
  let env ← importModules #[{ module := mod.toName }] {} (level := .private)
  if let "--opportunities" :: root :: rest := roots then
    return ← IO.println (← opportunities env root.toName rest).pretty
  if let "--summary" :: rest := roots then
    let [root] := rest | throw <| IO.userError "expected one theorem name"
    let some (.thmInfo _) := env.find? root.toName | throw <| IO.userError s!"expected theorem {root}"
    let (_, result) ← summary env root.toName
    return ← IO.println result.pretty
  if let "--audit" :: rest := roots then
    let [root, scope, file] := rest | throw <| IO.userError "expected theorem, namespace and list"
    return ← IO.println (← audit env root.toName scope.toName file).pretty
  if let "--compare" :: rest := roots then
    let [a, b] := rest | throw <| IO.userError "expected two theorem names"
    let (_, _, report) ← comparison env a.toName b.toName
    return ← IO.println report.pretty
  discard <| walk env (roots.toArray.map String.toName) true
