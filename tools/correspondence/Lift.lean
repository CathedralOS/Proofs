import Extract

/-! Lift local unary functions from the checked application fragment into
Omega definitions. The interface supplies only binder names and types.
Unary lambda lifting handles one carrier and one Strict parameter. The
module reader also handles explicit polymorphic calls to earlier helpers. -/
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

private structure Helper where
  name : String
  carrierLevels : List String
  isProof : Bool

private structure Context where
  lift : Option Interface := none
  carriers : List (String × String) := []
  strict : Option String := none
  earlier : List (String × Helper) := []

/-- The elaborator supplies implicit carrier arguments first. A data
definition infers its levels in Omega. A proof also takes the Strict level. -/
private def helperCall (ctx : Context) (name : String) (args : Array Call) : Except String Call := do
  let some helper := ctx.earlier.lookup name | throw s!"unknown helper {name}"
  let arity := helper.carrierLevels.length
  unless args.size ≥ arity do throw "missing carrier arguments"
  let mut levels := #[]
  let mut carriers := #[]
  -- A formal level may occur on several carriers. Emit it once, even
  -- when those carriers have distinct names in the caller.
  let mut assigned := []
  for x in args.take arity, formal in helper.carrierLevels do
    let some level := ctx.carriers.lookup x.head | throw "expected a bound carrier"
    unless x.args.isEmpty do throw "computed carrier argument"
    if let some previous := assigned.lookup formal then
      unless previous == level do throw "conflicting shared carrier level"
    else
      levels := levels.push level
      assigned := (formal, level) :: assigned
    carriers := carriers.push x.head
  let staticArgs ← if helper.isProof then do
    let some level := ctx.strict | throw "proof helper requires a Strict level"
    pure (levels.push level ++ carriers)
  else pure carriers
  let head := helper.name ++ "::<" ++ String.intercalate ", " staticArgs.toList ++ ">"
  return { head, args := (args.extract arity args.size).map Call.render }

private partial def term (ctx : Context) (scope : Array Call) (node : Json)
    (lifting := false) : Lower Call := do
  let obj ← liftM node.getObj?
  if let some value := obj.get? "var" then
    let some x := scope[← liftM value.getNat?]? | throw "unbound local"
    return x
  if let some fn := obj.get? "fn" then
    let args ← liftM (node.getObjVal? "args" >>= Json.getArr?)
    let actual ← args.mapM fun arg => term ctx scope arg lifting
    if let .ok name := fn.getObjValAs? String "const" then
      return ← liftM (helperCall ctx name actual)
    let mut call ← term ctx scope fn lifting
    for x in actual do
      call := { call with args := call.args.push x.render, capture := max call.capture x.capture }
    return call
  if let some rhs := obj.get? "let" then
    let value ← term ctx scope rhs lifting
    return ← term ctx (scope.push value) (← liftM (node.getObjVal? "body")) lifting
  if let some dom := obj.get? "domain" then
    if lifting then throw "nested lambda"
    let some sig := ctx.lift | throw "unexpected lambda in module body"
    let extended := scope.push { head := "lifted_arg" }
    let domain ← term ctx scope dom true
    let result ← term ctx extended (← liftM (node.getObjVal? "result")) true
    let body ← term ctx extended (← liftM (node.getObjVal? "body")) true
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
  let (value, helpers) ← (term { lift := some sig } scope body).run #[]
  let root := "public " ++ declaration sig sig.name sig.params sig.result value.render
  let header := "use {omega}/language/core/foundation.omg as proof;"
  return String.intercalate "\n\n" (header :: helpers.toList ++ [root]) ++ "\n"

def theoremSource (sig : Interface) (name : Name) : MetaM String := do
  let tree ← ReadProof.theoremBody name (sig.params.size + 1)
  IO.ofExcept (source sig tree)

/-- Extract only outer binder names. Nested arrows and applications may
contain their own commas. The two kernels and the separate comparison
of every reified type check the types themselves. -/
private def parameters (text : String) : Except String (Array String) := do
  let mut depth := 0
  let mut part := ""
  let mut names := #[]
  for c in (text ++ ",").toList do
    if c == '(' then depth := depth + 1
    if c == ')' then
      if depth == 0 then throw "unbalanced binder"
      depth := depth - 1
    if c == ',' && depth == 0 then
      let name :: _ :: _ := part.splitOn ": " | throw "expected a named binder"
      names := names.push name.trimAscii.toString
      part := ""
    else part := part.push c
  unless depth == 0 do throw "unbalanced binder"
  return names

/-- First occurrences of carrier levels follow declaration order. The optional
final level belongs exclusively to Strict, regardless of its spelling. -/
private def binders (header name : String) (proof : Bool) :
    Except String (List (String × String) × Option String × Array Call) := do
  let decl := (header.dropPrefix "public ").toString
  let start := s!"let {name}<"
  unless decl.startsWith start && decl.endsWith " =" do throw "expected a redacted header"
  let [telescope, _] := (decl.dropPrefix start).toString.splitOn "\n): "
    | throw "expected the end of the telescope"
  let [generic, args] := telescope.splitOn ">(" | throw "expected a polymorphic header"
  let mut levels := #[]
  let mut carriers := #[]
  for binding in generic.splitOn "," do
    let [binder, ty] := binding.trimAscii.toString.splitOn ": " | throw "invalid generic parameter"
    if ty == "|proof|::Level" && carriers.isEmpty then levels := levels.push binder
    else
      let some u := levels.find? (fun u => ty == s!"|proof|::Type<{u}>")
        | throw "invalid carrier level"
      carriers := carriers.push (binder, u)
  let order := (carriers.toList.map Prod.snd).eraseDups
  unless !carriers.isEmpty && levels.size == order.length + (if proof then 1 else 0) do
    throw "inconsistent universe roles"
  unless order == levels.toList.take order.length do throw "invalid carrier level"
  let strict := levels[order.length]?
  let sorts := (header.splitOn "|proof|::Strict<").drop 1
  unless sorts.all (fun s => strict.any (fun level => s.startsWith (level ++ ">"))) do
    throw "invalid Strict level"
  let names := carriers.map Prod.fst ++ (← parameters args)
  if (Std.HashSet.ofArray (levels ++ names)).size != names.size + levels.size then
    throw "ambiguous binders"
  return (carriers.toList, strict, names.map fun x => { head := x })

/-- Check the sharing pattern against the elaborated declaration before
discarding the explicit Lean sorts. Carrier names can be freely renamed. -/
private def checkLevels (name : Name) (levels : List String) : MetaM Unit := do
  let info ← getConstInfo name
  let order := levels.eraseDups
  unless order.length == info.levelParams.length do throwError "different carrier universe count"
  let params := order.zip info.levelParams
  Meta.forallBoundedTelescope info.type (some levels.length) fun xs _ => do
    unless xs.size == levels.length do throwError "missing carrier binder"
    for x in xs, level in levels do
      let some param := params.lookup level | throwError "unbound carrier level"
      unless (← Meta.inferType x) == mkSort (.succ (.param param)) do
        throwError "different carrier universe sharing"

structure Binding where
  lean : Name
  omega : String
  proof : Bool := true

private def moduleWith (read : Binding → Nat → MetaM Json)
    (bindings : List Binding) (interfaces : String) : MetaM String := do
  let mut earlier := []
  let mut lines := ["use {omega}/language/core/foundation.omg as proof;"]
  for b in bindings do
    let matchesName := fun (s : String) =>
      (s.dropPrefix "public ").startsWith s!"let {b.omega}<"
    let [header] := (interfaces.splitOn "\n\n").filter matchesName
      | throwError "expected one header for {b.omega}"
    let (carriers, strict, scope) ← IO.ofExcept (binders header b.omega b.proof)
    let levels := carriers.map Prod.snd
    checkLevels b.lean levels
    let body ← read b scope.size
    let (call, _) ← IO.ofExcept ((term { carriers, strict, earlier } scope body).run #[])
    lines := lines ++ [header ++ "\n  " ++ call.render ++ ";"]
    earlier := (b.lean.toString, ⟨b.omega, levels, b.proof⟩) :: earlier
  return String.intercalate "\n\n" lines ++ "\n"

def moduleSource := moduleWith fun b =>
  if b.proof then ReadProof.theoremBody b.lean else ReadProof.valueBody b.lean

/-- Receive.declareModule installs both proofs and data as safe definitions.
The proof flag still controls the Omega Strict universe at each use. -/
def recoveredSource := moduleWith fun b => ReadProof.valueBody b.lean

end Lift
