import FromHecke
import Lean.Util.CollectAxioms

namespace Inequality.Adic.Hecke.Checks
open Lean New Ratios

-- Neither nonzero condition can be dropped from the cancellation.
theorem badPair : (0 : ℂ) / 1 * ((1 : ℂ)⁻¹ ^ 2 * (1 ^ 2 / 0)) ≠ 1⁻¹ := by norm_num
theorem badRatio : (1 : ℂ) / 1 * ((0 : ℂ)⁻¹ ^ 2 * (0 ^ 2 / 1)) ≠ 1⁻¹ := by norm_num

-- The stronger estimate includes both signed exchanges in the same
-- five-unit allowance and does not require a sign on the direction.
example {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    {t : ℕ} {f : Family t} {a : Pairing f} {ρ : f.Twist → ℂ} {direction : ℝ}
    (d : Exchanges D a ρ direction) (hl : 45 ≤ D.logB) :
    valuations.Height (fun v => (ρ (a.choose v))⁻¹)
      (remaining D * (5 * allowance D - direction)) :=
  d.five hl

run_cmd do
  let prior ← getConstInfo ``Criterion.fromHeightCost
  let result ← getConstInfo ``Criterion.fromHecke
  let expected := prior.type.replace fun e =>
    if e.isConstOf ``Projection.ComparisonEstimates then
      some (mkConst ``Projection.HeckeEstimates)
    else none
  unless prior.type != expected && result.type == expected && result.levelParams.isEmpty do
    throwError "Changed field, premise or conclusions"
  unless (← collectAxioms ``Transported.recover_norm).isEmpty do
    throwError "Unexpected axioms in Omega cancellation"
  for name in #[``badPair, ``badRatio, ``Tests.height, ``Exchanges.five, ``Projection.heckeCost,
      ``Criterion.fromHecke] do
    let used ← collectAxioms name
    unless used.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name} in {used}"
    logInfo m!"{name} uses {used}"

-- Follow definitions and theorem bodies, ignoring references only in types.
run_cmd do
  let env ← getEnv
  let modules := #[`FromHecke, `HeckeSystem, `Exchange, `MainRatio, `TestPairs]
  let mut pending := #[``Criterion.fromHecke]
  let mut used : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if used.contains name then continue
    used := used.insert name
    let some i := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in #[``Criterion.fromHeightCost, ``Exchanges.five, ``counts, ``Tests.height,
      ``testProduct, ``projected_eq, ``Transported.recover_norm] do
    unless used.contains name do throwError "Missing proof path to {name}"

end Inequality.Adic.Hecke.Checks
