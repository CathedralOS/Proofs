import IntegralRank
import LocalCost
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

/-- Counting each column only once loses a factor of two in the mixed orbit. -/
theorem mixed_entry :
    orbitEntry (Matrix.of fun (_ _ : Fin 2) => (1 : ℤ))
      (label (id : Word 2 2)) (label id) = 2 := by
  simp only [orbitEntry, Matrix.of_apply, Finset.prod_const_one]
  rw [← Finset.sum_filter, Finset.sum_const, mixed_size]
  norm_num

/-- Degree one would give 2 on a doubled identity. The actual degree
    is at least two for every admissible choice of the source data. -/
theorem central_not_linear : centralWeight D ((2 : ℕ) : E D) ≠ (2 : ℕ) := by
  have count : 2 ≤ (active D).card := by
    rw [card_active, towerDeg_eq]
    have pos : 0 < l₀ (@Data.towerExp P (Quadratic.fields cutoff) D) := by
      unfold l₀
      positivity
    exact le_trans (show 2 ≤ 3 * l₀ (@Data.towerExp P (Quadratic.fields cutoff) D) by omega)
      (Nat.le_mul_of_pos_right _ (by positivity))
  have degree : 1 < totalDegree D :=
    count.trans (Nat.le_mul_of_pos_left _ (order_pos D))
  have gt : (2 : ℕ) ^ 1 < 2 ^ totalDegree D := Nat.pow_lt_pow_right (by decide) degree
  rw [central_nat, ← Nat.cast_pow]
  intro eq
  exact gt.ne' ((Nat.cast_injective eq).trans (pow_one _).symm)

open Lean in
run_cmd do
  let modules := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``form_span false modules
  for step in [``from_representatives, ``decompose_clear, ``translate_integral,
      ``normalized_action, ``clear_natural, ``arithmetic_scale, ``arithmetic_embedding,
      ``integer_embedding, ``scale_orbit, ``local_stable, ``orbit_eq_of_filling,
      ``map_orbit, ``integral_entry, ``integral_span, ``Grid.uniform] do
    unless used.contains step do throwError "Missing dependency on {step}"
  for name in [``identity_orbit, ``arithmetic_mul, ``central_base, ``source_scalar,
      ``stable, ``form_span, ``integral_smul, ``scalar_stable, ``integral_free, ``integral_rank,
      ``mixed_entry, ``central_not_linear] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Checked integral Schur action, denominator bounds, span and scalar stability"

end Inequality.Ramification.Symmetric
end
