import FromComparison
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Comparison.Checks
open Lean Module Real

-- In dimension one the determinant is exactly the multiplier. Take the
-- ambient and source spaces to coincide, with the identity projection.
def scalar (a : ℂ) : Lift 1 where
  n := 1
  lift := LinearMap.id
  injective := Function.injective_id
  test := LinearMap.id
  project := LinearMap.id
  projected _ := rfl
  compare := a • (1 : End ℂ (Vec 1))
  good := Set.univ
  admissible _ := Set.mem_univ _

theorem scalarDet (a : ℂ) : (scalar a).compress.det = a := by
  change LinearMap.det (a • (1 : End ℂ (Vec 1))) = a
  rw [LinearMap.det_smul]
  simp [Vec]

-- A clearing allowance of zero cannot hide division by the prime.
theorem primeCost (v : Place) :
    ¬ Nonempty ((scalar (prime v : ℂ)⁻¹).Clearing v 0) := by
  rintro ⟨h⟩
  have le := Lift.finite _ h
  rw [scalarDet, map_inv₀, here, inv_inv, mul_zero, exp_zero] at le
  exact v.below.prop.one_lt.not_ge (Nat.cast_le_one.mp le)

-- A factor two in dimension one cannot be certified at cost zero.
theorem doubleCost :
    ¬ Nonempty ((scalar 2).Energy (RingEquiv.refl ℂ) 0) := by
  rintro ⟨h⟩
  have le := Lift.infinite _ h
  rw [scalarDet, RingEquiv.refl_apply, mul_zero, exp_zero] at le
  norm_num at le

-- But the sharp logarithmic cost is attainable.
def doubleEnergy : (scalar 2).Energy (RingEquiv.refl ℂ) (log 2) where
  sq z := ‖z (0 : Fin 1)‖ ^ 2
  positive z hz := by
    have nz : z 0 ≠ 0 := by
      intro h
      exact hz (funext fun i => by rw [Subsingleton.elim i 0]; exact h)
    exact pow_pos (norm_pos_iff.mpr nz) _
  scale α z := by
    change ‖α * z 0‖ ^ 2 = ‖α‖ ^ 2 * ‖z 0‖ ^ 2
    rw [norm_mul, mul_pow]
  contract _ _ := le_rfl
  short z := by
    change ‖(2 : ℂ) * z 0‖ ^ 2 ≤ exp (log 2) ^ 2 * ‖z 0‖ ^ 2
    rw [exp_log (by norm_num), norm_mul, mul_pow]
    simp

run_cmd do
  let prior ← getConstInfo ``Criterion.fromThreshold
  let target ← getConstInfo ``Criterion.fromComparison
  let expected := prior.type.replace fun e =>
    if e.isConstOf ``Projection.ChainEstimates then
      some (mkConst ``Projection.ComparisonEstimates)
    else none
  unless expected != prior.type && expected == target.type && target.levelParams.isEmpty do
    throwError "Changed the field choice, premise or endpoint"
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``primeCost, ``doubleCost, ``doubleEnergy, ``Coordinates.primitive,
      ``Operators.compression, ``Projection.comparison, ``Criterion.fromComparison] do
    let used ← collectAxioms name
    unless used.all permitted.contains do
      throwError "Unexpected axioms for {name} in {used}"
    logInfo m!"{name} uses {used}"

-- Follow proof bodies only. The comparison evidence must reach both
-- determinant estimates and the actual Omega cancellation proof.
run_cmd do
  let env ← getEnv
  let modules := #[`FromComparison, `ComparisonBounds, `ComparisonMaps, `IntegralEigen,
    `SingleLift, `Compression, `Allowance]
  let mut pending := #[``Criterion.fromComparison]
  let mut used : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if used.contains name then continue
    used := used.insert name
    let some i := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in #[``Criterion.fromThreshold, ``Operators.compression, ``Lift.determinant,
      ``Lift.finite, ``Lift.infinite, ``Coordinates.primitive, ``Transported.cancel] do
    unless used.contains name do throwError "No proof path from the endpoint to {name}"

end Inequality.Adic.Comparison.Checks
end
