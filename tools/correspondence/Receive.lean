import Lean

/-! Interpret the checked receiver's nameless module rows as Lean expressions.
The caller supplies the entire ordered index/name table and must check the
result against a separate statement or reference module. JSON by itself
does not authenticate a Psi artifact. -/
namespace Receive
open Lean

private structure Helper where
  name : Name
  arity : Nat
  strict : Option Nat

private structure Usage where
  carriers : Std.HashSet Nat := {}
  strict : Option Nat := none
  nodes : Nat := 0

private abbrev Reader := StateT Usage (Except String)

private def param (i : Nat) : Name := if i == 0 then `u else Name.mkSimple s!"u{i}"

/-- A parameter is either a Lean carrier level or the single erased Strict
level. Calls constrain the caller's levels even when no sort mentions them. -/
private def useLevel (arity : Nat) (slot : Json) (isStrict : Bool) : Reader Nat := do
  let i ← liftM slot.getNat?
  unless i < arity do throw "unknown universe"
  let seen ← get
  if isStrict then
    if seen.carriers.contains i then throw "mixed carrier and Strict universe"
    if seen.strict.any (· != i) then throw "multiple Strict universes"
    set { seen with strict := some i }
  else
    if seen.strict == some i then throw "mixed carrier and Strict universe"
    set { seen with carriers := seen.carriers.insert i }
  return i

private abbrev Helpers := Std.HashMap Nat Helper

private partial def term (lists : Bool) (helpers : Helpers) (arity depth bound : Nat) (node : Json) :
    Reader Expr := do
  if depth >= 128 || (← get).nodes >= 100000 then throw "exceeded receiver export budget"
  modify fun s => { s with nodes := s.nodes + 1 }
  let child := term lists helpers arity (depth + 1)
  match node with
  | .arr #[.str "type", level] =>
    return mkSort (.succ (.param (param (← useLevel arity level false))))
  | .arr #[.str "strict", level] =>
    discard <| useLevel arity level true
    return mkSort .zero
  | .arr #[.str "list", i] =>
    unless lists do throw "unexpected list family"
    return mkConst ``List [.param (param (← useLevel arity i false))]
  | .arr #[.str "listRec", i, u] =>
    unless lists do throw "unexpected list recursor"
    -- Omega orders the element level before the Type-valued motive level.
    -- Lean abstracts the motive first and uses Sort, with Type u = Sort (u+1).
    return mkConst ``List.rec [.succ (.param (param (← useLevel arity u false))),
      .param (param (← useLevel arity i false))]
  | .arr #[.str "const", key, .arr levels] =>
    let some helper := helpers[← liftM key.getNat?]? | throw "unknown or forward helper"
    unless levels.size == helper.arity do throw "wrong helper universe arity"
    let mut actual := #[]
    for slot in levels, j in [:levels.size] do
      let erased := helper.strict == some j
      let i ← useLevel arity slot erased
      unless erased do actual := actual.push (Level.param (param i))
    return mkConst helper.name actual.toList
  | .arr #[.str "var", index] =>
    let i ← liftM index.getNat?
    unless i < bound do throw "unbound variable"
    return mkBVar i
  | .arr #[.str "apply", fn, arg] =>
    return mkApp (← child bound fn) (← child bound arg)
  | .arr #[.str "pi", dom, body] =>
    return mkForall .anonymous .default (← child bound dom) (← child (bound + 1) body)
  | .arr #[.str "lambda", dom, body] =>
    return mkLambda .anonymous .default (← child bound dom) (← child (bound + 1) body)
  | _ => throw "unexpected receiver term"

private def rows (expected : List (Nat × Name)) (input : Array Json) (lists := false) :
    Except String (Array DefinitionVal) := do
  unless !expected.isEmpty && input.size == expected.length do
    throw "unexpected declaration count"
  let mut helpers : Helpers := {}
  let mut names : NameSet := {}
  let mut next := 0
  let mut nodes := 0
  let mut defs := #[]
  for row in input, (index, name) in expected do
    unless (← row.getObj?).size == 4 do throw "unexpected receiver fields"
    unless (← (← row.getObjVal? "index").getNat?) == index && next ≤ index do
      throw "unexpected declaration index"
    if name.isAnonymous || names.contains name then throw "invalid or duplicate Lean name"
    let arity ← (← row.getObjVal? "levels").getNat?
    let read := term lists helpers arity 0 0
    let (type, seen) ← (read (← row.getObjVal? "type")).run { nodes }
    let (value, seen) ← (read (← row.getObjVal? "body")).run seen
    unless seen.carriers.size + (if seen.strict.isSome then 1 else 0) == arity do
      throw "unaccounted universe"
    let levelParams := seen.carriers.toArray.qsortOrd.toList.map param
    defs := defs.push { name, levelParams, type, value, hints := .regular 1, safety := .safe }
    helpers := helpers.insert index { name, arity, strict := seen.strict }
    names := names.insert name
    next := index + 1
    nodes := seen.nodes
  return defs

/-- Decode only. Well-scoped expressions may still fail the kernel. -/
def decodeModule (expected : List (Nat × Name)) (input : String) :
    Except String (Array DefinitionVal) := do
  rows expected (← (← Json.parse input).getArr?)

/-- Check the complete block in a private kernel environment before adding
any helpers to the caller's environment. This also catches name collisions. -/
private def declareRows (decoded : Except String (Array DefinitionVal)) : CoreM Unit := do
  let defs ← match decoded with
    | .ok defs => pure defs
    | .error msg => throwError "invalid receiver module, {msg}"
  let limit := (Core.getMaxHeartbeats (← getOptions)).toUSize
  let mut kernel := (← getEnv).toKernelEnv
  for d in defs do
    match kernel.addDeclCore limit 4096 (.defnDecl d) none with
    | .ok next => kernel := next
    | .error e => throwKernelException e
  for d in defs do
    addDecl (.defnDecl d)

def declareModule (expected : List (Nat × Name)) (input : String) : CoreM Unit :=
  declareRows (decodeModule expected input)

/-- Only for the traversal receiver, after it has checked the list declaration block. -/
def declareListModule (expected : List (Nat × Name)) (input : String) : CoreM Unit :=
  declareRows (do rows expected (← (← Json.parse input).getArr?) true)

/-- The original single-definition entry point retains its stricter shape.
Only carrier 0 and Strict 1 are admitted, with no global references. -/
def decode (input : String) : Except String (Expr × Expr) := do
  let .arr #[row] ← Json.parse input | throw "expected exactly one declaration"
  unless (← (← row.getObjVal? "levels").getNat?) == 2 do throw "expected two universes"
  let index ← (← row.getObjVal? "index").getNat?
  let #[d] ← rows [(index, `Probe)] #[row] | throw "expected one definition"
  unless d.levelParams == [`u] && d.type.hasLevelParam && d.value.hasLevelParam do
    throw "missing carrier universe"
  unless (d.type.find? (· == mkSort .zero)).isSome do throw "missing Strict universe"
  return (d.type, d.value)

def declare (name : Name) (input : String) : CoreM Unit := do
  let .ok (type, value) := decode input | throwError "invalid receiver proof"
  addDecl (.defnDecl { name, type, value, levelParams := [`u], hints := .regular 1, safety := .safe })

end Receive
