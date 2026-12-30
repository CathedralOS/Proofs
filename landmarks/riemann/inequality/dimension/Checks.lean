
open Lean in
run_cmd do
  let env ← getEnv
  let owned := #[`Background, `Positive, `Analytic, `Systems, `Model, `Averaging, `Stabilizers,
    `Field, `Tower, `Split, `Discriminant, `Realize, `Projectors, `Divisibility, `HeightBase, `Covolume, `Sharp]
  let mut pending := #[``Criterion.fromMatchedDimension]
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
  for obsolete in [``Criterion.fromSharpRemainder, ``Projection.sharp18, ``Transported.index_budget,
      ``Criterion.fromCovolume, ``Inequality.Spread.comparison20, ``Projection.sharp20] do
    if visited.contains obsolete then throwError "Used the old route via {obsolete}"
  let previous ← IO.ofExcept <| Json.parse (include_str "covolume.json")
  let names ← IO.ofExcept <| (previous.getObjVal? "omega_translations").bind
    (fromJson? (α := Array String))
  let expected := (names.erase "Transported.index_budget").push "Transported.joint_cost"
  unless saved.qsort (· < ·) == expected.qsort (· < ·) do
    throwError "Unexpected Omega dependencies {saved}"
  for name in [``Projection.sharp10, ``Inequality.Covolume.comparison10, ``Inequality.Divisibility.fullIndex,
      ``Inequality.Spread.fullCount, ``Inequality.Covolume.compareFamily, ``Inequality.Covolume.budget10,
      ``Inequality.Covolume.exact_long, ``Transported.joint_cost, ``Transported.recover_height] do
    unless visited.contains name do throwError "Skipped {name}"
  unless (← collectAxioms ``Transported.joint_cost).isEmpty do
    throwError "Recovered proof uses axioms"
  for name in [``Projection.sharp10, ``Criterion.fromMatchedDimension, ``Inequality.Covolume.budget9Fails] do
    let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
    unless (← collectAxioms name).all allowed.contains do
      throwError "Unexpected axiom in {name}"
  logInfo m!"Checked {saved.size} saved terms in the matched dimension route"

open New in
example (fields : Construction.Fields) (inputs : Projection.MatchedEstimates fields)
    {P : Parameters} (D : @Data P fields) (hl : 45 ≤ D.logB) :
    D.m * D.totalRemainder ≤ 10 * (D.f * D.a * D.logB ^ 4) :=
  Projection.sharp10 fields inputs D hl

-- The previous numerical hypotheses alone allow full = 2 even when
-- both the retained and selection dimensions are 1.
example : ∃ full p s : ℕ, ∃ omitted : ℝ, omitted ≤ 2⁻¹ ∧
    (1 - omitted) * full ≤ s ∧ s ≤ p ∧ ¬full ≤ p := by
  exact ⟨2, 1, 1, 2⁻¹, by norm_num⟩
