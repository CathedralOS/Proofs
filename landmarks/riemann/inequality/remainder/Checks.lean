
namespace RemainderChecks
open Lean

-- Require a path through the new numerical estimate. In particular, replacing
-- the endpoint by an alias of the earlier theorem must fail.
run_cmd do
  let old ← getConstInfo ``Criterion.fromCovolume
  let result ← getConstInfo ``Criterion.fromSharpRemainder
  unless result.type == old.type && result.levelParams.isEmpty do
    throwError "Changed assumptions or conclusions"
  for (caller, step) in [
      (``Criterion.fromSharpRemainder, ``Projection.remainder18),
      (``Criterion.fromSharpRemainder, ``Criterion.fromArithmetic),
      (``Projection.remainder18, ``Projection.sharp18),
      (``Projection.sharp18, ``Inequality.Covolume.comparison18),
      (``Inequality.Covolume.comparison18, ``Inequality.Covolume.compareFamily),
      (``Inequality.Covolume.compareFamily, ``Inequality.Covolume.exact_long),
      (``Inequality.Covolume.comparison18, ``Inequality.Covolume.budget18),
      (``Inequality.Covolume.compareFamily, ``Transported.cancel_average),
      (``Inequality.Covolume.exact_long, ``Inequality.Covolume.Bounds.height),
      (``Inequality.Covolume.budget18, ``Transported.deduct),
      (``Inequality.Covolume.budget18, ``Inequality.Spread.budget20)] do
    let some body := (← getConstInfo caller).value? (allowOpaque := true)
      | throwError "Missing proof of {caller}"
    unless body.getUsedConstantsAsSet.contains step do
      throwError "{caller} must use {step}"
  unless (← collectAxioms ``Transported.deduct).isEmpty do
    throwError "The saved Omega proof depends on axioms"
  for name in [``Projection.sharp18, ``Criterion.fromSharpRemainder, ``Inequality.Covolume.budget17Fails] do
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless (← collectAxioms name).all allowed.contains do
      throwError "Unexpected axiom in {name}"

open New in
example (fields : Construction.Fields) (inputs : @Projection.CovolumeEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 18 * (D.f * D.a * D.logB ^ 4) :=
  @Projection.sharp18 fields inputs P D hl

end RemainderChecks

open Lean in
run_cmd do
  let env ← getEnv
  let owned := #[`Background, `Positive, `Analytic, `Systems, `Model, `Averaging, `Stabilizers,
    `Field, `Tower, `Split, `Discriminant, `Realize, `Projectors, `Divisibility, `HeightBase, `Covolume]
  let mut pending := #[``Criterion.fromSharpRemainder]
  let mut visited : NameSet := {}
  let mut saved := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if visited.contains name then continue
    if let some i := env.getModuleIdxFor? name then
      unless owned.contains env.header.moduleNames[i.toNat]! do continue
    visited := visited.insert name
    if name.getPrefix == `Transported then saved := saved.push name.toString
    if let some value := (← getConstInfo name).value? (allowOpaque := true) then
      pending := pending ++ value.getUsedConstantsAsSet.toList.toArray
  for obsolete in [``Criterion.fromCovolume, ``Inequality.Spread.comparison20, ``Projection.sharp20] do
    if visited.contains obsolete then throwError "Used the old route via {obsolete}"
  let previous ← IO.ofExcept <| Json.parse (include_str "covolume.json")
  let names ← IO.ofExcept <| (previous.getObjVal? "omega_translations").bind
    (fromJson? (α := Array String))
  unless saved.qsort (· < ·) == (names.push "Transported.deduct").qsort (· < ·) do
    throwError "Unexpected set of saved definitions {saved}"
  logInfo m!"Checked {saved.size} Omega definitions in the sharper route"
