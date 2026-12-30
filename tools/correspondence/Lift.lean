import Extract

/-! Lift local unary functions from the checked application fragment into
Omega definitions. The interface supplies only binder names and types.
This reader handles one carrier and one Strict parameter. -/
namespace Lift
open Lean

structure Binder where
  name : String
  type : String
  newline : Bool := true

structure Interface where
  name : String
  carrier : String
  params : Array Binder
  result : String

private def declaration (sig : Interface) (name : String) (params : Array Binder)
    (result body : String) : String := Id.run do
  let mut text := s!"let {name}<u: |proof|::Level, v: |proof|::Level, {sig.carrier}: |proof|::Type<u>>("
  for p in params, i in [:params.size] do
    if i != 0 then text := text ++ ","
    text := text ++ (if p.newline then "\n    " else " ") ++ s!"{p.name}: {p.type}"
  return text ++ s!"\n): {result} =\n  {body};"

private structure Call where
  head : String
  args : Array String := #[]
  -- Prefix length of the outer telescope needed to close this term.
  capture : Nat := 0
  deriving Inhabited

private def Call.render (c : Call) :=
  if c.args.isEmpty then c.head else c.head ++ "(" ++ String.intercalate ", " c.args.toList ++ ")"

private abbrev Lower := StateT (Array String) (Except String)

private partial def term (sig : Interface) (scope : Array Call) (node : Json)
    (lifting := false) : Lower Call := do
  let obj ← liftM node.getObj?
  if let some value := obj.get? "var" then
    let some x := scope[← liftM value.getNat?]? | throw "unbound local"
    return x
  if let some fn := obj.get? "fn" then
    let mut call ← term sig scope fn lifting
    for arg in (← liftM (node.getObjVal? "args" >>= Json.getArr?)) do
      let x ← term sig scope arg lifting
      call := { call with args := call.args.push x.render, capture := max call.capture x.capture }
    return call
  if let some rhs := obj.get? "let" then
    let value ← term sig scope rhs lifting
    return ← term sig (scope.push value) (← liftM (node.getObjVal? "body")) lifting
  if let some dom := obj.get? "domain" then
    if lifting then throw "nested lambda"
    let extended := scope.push { head := "lifted_arg" }
    let domain ← term sig scope dom true
    let result ← term sig extended (← liftM (node.getObjVal? "result")) true
    let body ← term sig extended (← liftM (node.getObjVal? "body")) true
    let n := max domain.capture (max result.capture body.capture)
    let captured := sig.params.extract 0 n
    let params := captured.push { name := "lifted_arg", type := domain.render }
    let name := s!"lifted_{(← get).size}"
    modify (·.push (declaration sig name params result.render body.render))
    return { head := s!"{name}::<u, v, {sig.carrier}>", args := captured.map (·.name), capture := n }
  throw "unsupported constant or proof term"

def source (sig : Interface) (body : Json) : Except String String := do
  let names := #[sig.name, sig.carrier] ++ sig.params.map (·.name)
  if (Std.HashSet.ofArray names).size != names.size || names.any (·.startsWith "lifted_") then
    throw "ambiguous interface binders"
  let mut scope : Array Call := #[{ head := sig.carrier }]
  for p in sig.params do
    scope := scope.push { head := p.name, capture := scope.size }
  let (value, helpers) ← (term sig scope body).run #[]
  let root := "public " ++ declaration sig sig.name sig.params sig.result value.render
  let header := "use {omega}/language/core/foundation.omg as proof;"
  return String.intercalate "\n\n" (header :: helpers.toList ++ [root]) ++ "\n"

def theoremSource (sig : Interface) (name : Name) : MetaM String := do
  let tree ← ReadProof.theoremBody name (sig.params.size + 1)
  IO.ofExcept (source sig tree)

end Lift
