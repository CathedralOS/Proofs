import HeckeRealization
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

/-- Multiplication by p hides a denominator if the conjugate gauge
    does not act by its adjoint inverse. -/
theorem bad_gauge (v : Place) :
    value v 1 ≤ 1 ∧ value v (prime v * (prime v : ℂ)⁻¹) ≤ 1 ∧
      1 < value v (1 * (prime v : ℂ)⁻¹) := by
  have hp : (1 : ℝ) < prime v := by exact_mod_cast v.below.prop.one_lt
  have nz : (prime v : ℂ) ≠ 0 := by exact_mod_cast v.below.prop.ne_zero
  simpa only [mul_inv_cancel₀ nz, map_one, one_mul, map_inv₀, here, inv_inv, le_refl,
    true_and] using hp

/-- Equal dimensions and traces do not suffice for the transfer. -/
theorem bad_transfer :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![2, 0; 0, 2]
    A.trace = B.trace ∧ A.det ≠ B.det := by
  norm_num [Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two]

open Lean

run_cmd do
  let env ← getEnv
  let modules := #[`HeckeRealization, `RallisProduct, `TwistedMetric, `LocalPairing, `WeylMetric]
  let mut pending := #[``Tower.Inputs.realize]
  let mut used : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if used.contains name then continue
    used := used.insert name
    let some i := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in #[``Tower.pairing, ``Rows.positive, ``Rows.fixed, ``Rows.energy_eq,
      ``Evaluation.positive, ``Evaluation.pairing, ``Gauge.bound, ``Gauge.transport, ``mem_ball,
      ``Rallis.volume, ``Rallis.factor, ``Rallis.step_product, ``Gram.pos, ``transfer,
      ``ordered_det, ``LinearMap.finrank_maxGenEigenspace_eq] do
    unless used.contains name do throwError "Missing proof path to {name}"
  for name in #[``Tower.Inputs.realize, ``bad_gauge, ``bad_transfer] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name} in {axioms}"
  logInfo "Verified gauge transport, metric positivity and determinant comparison"

end Inequality.Adic.Metrics
end
