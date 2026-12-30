import Receive

open Lean

-- These controls operate after JSON decoding, independently of the
-- receiver and the source compiler.
run_meta do
  let proof := include_str "proof.json"
  let .arr #[row] ← IO.ofExcept (Json.parse proof) | throwError "expected one definition"
  let .ok (type, value) := Receive.decode proof | throwError "refused the original definition"
  unless type != value do throwError "unexpected reflexive example"
  let recode (replacement : Json) := Json.compress (.arr #[row.setObjVal! "body" replacement])
  for invalid in [Json.compress (.arr #[row, row]),
      recode (.arr #[.str "const", .num 0, .arr #[]]),
      recode (.arr #[.str "var", .num 0]),
      recode (.arr #[.str "strict", .num 0]),
      recode (.arr #[.str "type", .num 1])] do
    if (Receive.decode invalid).isOk then throwError "malformed receiver term accepted"
  -- A well-scoped body with the wrong type must reach the kernel and fail there.
  let wrong := recode (← IO.ofExcept (row.getObjVal? "type"))
  let .ok (badType, badBody) := Receive.decode wrong | throwError "invalid control"
  let check (ty body : Expr) :=
    Declaration.defnDecl {
      name := `Probe, type := ty, value := body, levelParams := [`u],
      hints := .regular 1, safety := .safe }
  let kernel := (← getEnv).toKernelEnv
  unless (kernel.addDeclCore 0 4096 (check type value) none).isOk do
    throwError "kernel refused the original proof"
  let .error (.declTypeMismatch ..) := kernel.addDeclCore 0 4096 (check badType badBody) none
    | throwError "expected a declaration type mismatch"
  liftM <| Receive.declare `Transported.deduct proof
  unless (← collectAxioms `Transported.deduct).isEmpty do throwError "unexpected axiom"
