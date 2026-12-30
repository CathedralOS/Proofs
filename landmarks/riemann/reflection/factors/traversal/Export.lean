-- Appended to Lift.lean by the local replay. Input is checked Lean only.
namespace Lift
open Lean Meta

private def identifier (name : Name) : MetaM String := do
  let .str .anonymous s := name | throwError "expected a simple binder name"
  unless s.toList.head?.any Char.isAlpha &&
      s.toList.all (fun c => c.isAlphanum || c == '_') do throwError "invalid Omega identifier {s}"
  return s

/-- A variable may denote the recursive result in the cons branch. All
other applications use local binders or a previously checked definition. -/
private partial def app (ctx : Context) (vars : Array Expr) (scope : Array Call)
    (expr : Expr) : MetaM Call := do
  let e := expr.consumeMData
  let args ← e.getAppArgs.mapM (app ctx vars scope)
  match e.getAppFn.consumeMData with
  | .const name _ => IO.ofExcept (helperCall ctx name.toString args)
  | .fvar id =>
    let some idx := vars.idxOf? (.fvar id) | throwError "unknown free variable"
    let some x := scope[idx]? | throwError "unbound local"
    return { x with args := x.args ++ args.map Call.render }
  | _ => throwError "unsupported traversal expression {e}"

private partial def renderType (ctx : Context) (vars : Array Expr) (scope : Array Call)
    (expr : Expr) : MetaM String := do
  let e := expr.consumeMData
  match e with
  | .sort .zero => return "|proof|::Strict<v>"
  | .forallE _ domain body .default =>
    let ty ← renderType ctx vars scope domain
    let name := s!"arg{scope.size}"
    let dependent := body.hasLooseBVar 0
    let lhs := if dependent then s!"({name}: {ty})" else if domain.isForall then s!"({ty})" else ty
    return ← withLocalDeclD .anonymous domain fun x => do
      let rhs ← renderType ctx (vars.push x) (scope.push { head := name }) (body.instantiate1 x)
      return lhs ++ " -> " ++ rhs
  | _ =>
    if e.isAppOfArity ``List 1 then
      let carrier ← app ctx vars scope e.appArg!
      unless carrier.args.isEmpty && (ctx.carriers.lookup carrier.head).isSome do
        throwError "expected a bound list carrier"
      return s!"Items<{carrier.head}>"
    return (← app ctx vars scope e).render

/-- Lower the full non-dependent recursor, including its actual nil and
cons terms. A recursive invocation changes only the matched parameter. -/
private def matchList (ctx : Context) (b : Binding) (vars : Array Expr) (scope : Array Call)
    (result body : Expr) : MetaM String := do
  let #[elem, motive, nil, cons, xs] := body.getAppArgs
    | throwError "expected the fully applied list recursor"
  unless vars.back? == some xs do throwError "expected recursion over the final parameter"
  let list ← inferType xs
  let .sort (.succ w) ← inferType elem | throwError "expected list carrier in Type"
  let .sort (.succ u) ← inferType result | throwError "expected result in Type"
  let .lam _ domain target .default := motive.consumeMData | throwError "expected explicit motive"
  unless list == mkApp (mkConst ``List [w]) elem && domain == list &&
      target.consumeMData == result && result.isFVar &&
      body.getAppFn == mkConst ``List.rec [.succ u, w] do
    throwError "expected constant list motive at the declared universes"
  let base ← app ctx vars scope nil
  let step ← lambdaBoundedTelescope cons 3 fun fields step => do
    let #[head, tail, prior] := fields | throwError "expected three step binders"
    unless (← inferType head) == elem && (← inferType tail) == list &&
        (← whnf (← inferType prior)) == result do throwError "wrong step domains"
    let self : Helper := ⟨b.omega, ctx.carriers.map Prod.snd, true⟩
    let next := {ctx with earlier := [(b.lean.toString, self)]}
    let recurse ← IO.ofExcept (helperCall next b.lean.toString (scope.pop.push { head := "tail" }))
    let locals := scope ++ #[{ head := "head" }, { head := "tail" }, recurse]
    app ctx (vars ++ fields) locals step
  return "match " ++ scope.back!.head ++ " {\n    Items::Nil -> " ++ base.render ++
    ",\n    Items::Cons { head, tail } -> " ++ step.render ++ "\n  }"

private def traversal (bindings : List Binding) (expand : List Name) : MetaM String := do
  let mut earlier := []
  let mut lines := ["use {omega}/language/core/foundation.omg as proof;",
    "public data Items<I> { case Nil; case Cons(head: I, tail: Items<I>); }"]
  for b in bindings do
    let .defnInfo info ← getConstInfo b.lean | throwError "expected definition {b.lean}"
    unless info.safety == .safe && (← collectAxioms b.lean).isEmpty do
      throwError "expected safe axiom-free definition"
    let levels ← info.levelParams.mapM identifier
    let value ← Compare.expand expand info.value
    let (source, carriers) ← forallTelescope info.type fun vars result => do
      let mut names := levels ++ ["v", "Items", "head", "tail"] ++ bindings.map (·.omega)
      let mut generics := (levels ++ ["v"]).map fun u => s!"{u}: |proof|::Level"
      let mut ctx : Context := { earlier, strict := some "v" }
      let mut args := #[]
      let mut scope : Array Call := #[]
      let mut body := value
      for x in vars do
        let .lam _ _ inner .default := body.consumeMData | throwError "expected explicit parameters"
        body := (inner.instantiate1 x).consumeMData
        let name ← identifier (← x.fvarId!.getUserName)
        if names.contains name || name.startsWith "arg" then throwError "reserved binder {name}"
        names := name :: names
        let ty ← inferType x
        if let .sort (.succ (.param level)) := ty then
          unless args.isEmpty do throwError "misplaced type parameter"
          let u ← identifier level
          generics := generics ++ [s!"{name}: |proof|::Type<{u}>"]
          ctx := { ctx with carriers := ctx.carriers ++ [(name, u)] }
        else
          let domain ← renderType ctx (vars.take scope.size) scope ty
          args := args.push s!"{name}: {domain}"
        scope := scope.push { head := name }
      checkLevels b.lean (ctx.carriers.map Prod.snd)
      let ty ← renderType ctx vars scope result
      let rhs ← if body.isAppOf ``List.rec then matchList ctx b vars scope result body
        else pure (← app ctx vars scope body).render
      let generic := String.intercalate ", " generics
      let params := String.intercalate ",\n    " args.toList
      return (s!"public let {b.omega}<{generic}>(\n    {params}\n): {ty} =\n  {rhs};", ctx.carriers)
    lines := lines ++ [source]
    earlier := (b.lean.toString, ⟨b.omega, carriers.map Prod.snd, true⟩) :: earlier
  return String.intercalate "\n\n" lines ++ "\n"

-- Same result type, but the step discards the recursive product.
private noncomputable def shallow (X W : Type u) (I : Type w)
    (one : X) (mul : X → X → X) (P : X → Prop)
    (pack : ∀ x, P x → W) (value : W → X) (valid : ∀ t, P (value t))
    (f : I → X) (closed : ∀ x y, P x → P y → P (mul x y))
    (unit : P one) (each : ∀ i, P (f i)) (xs : List I) : W :=
  @List.rec I (fun _ => W) (pack one unit)
    (fun j _ _ => Reference.extend X W I mul P pack value valid f closed each j (pack one unit)) xs

private noncomputable def earlierList (X : Type u) (I : Type w) (xs : List I) (base : X) : X :=
  @List.rec I (fun _ => X) base (fun _ _ prior => prior) xs

private noncomputable def hiddenStep (X : Type u) (I : Type w) (base : X)
    (step : I → List I → X → X) (xs : List I) : X :=
  @List.rec I (fun _ => X) base step xs

run_meta do
  let extend : Binding := ⟨``Reference.extend, "extend", true⟩
  let product : Binding := ⟨``Reference.checkedProduct, "checked_product", true⟩
  let expand := [``Reference.closedStep]
  let reject (b : Binding) (why : String) := do
    let accepted ← try
      discard <| traversal [b] expand
      pure true
    catch e =>
      unless (← e.toMessageData.toString).contains why do throw e
      pure false
    if accepted then throwError "expected refusal for {why}"
  reject product "unknown helper Reference.extend"
  reject ⟨``earlierList, "earlier_list", true⟩ "recursion over the final parameter"
  reject ⟨``hiddenStep, "hidden_step", true⟩ "expected three step binders"
  IO.FS.writeFile "authored.omg" (← traversal [extend, product] expand)
  IO.FS.writeFile "shallow.omg" (← traversal [extend, {product with lean := ``shallow}] expand)

end Lift
