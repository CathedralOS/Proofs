import GaugeSource
import GaugeRank
import LocalCost
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Localize
open Matrix Finset
open scoped Matrix
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Denominators Weights
open _root_.Inequality.Ramification.Symmetric
attribute [local instance] Quadratic.Level.residueClass adelicStar

open IsDedekindDomain HeightOneSpectrum
variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

theorem at_identity (v : BasisIndex D → E D) (w : Place D) :
    IntegralAt D 1 v w ↔ ∀ s, w.valuation (E D) (v s) ≤ 1 := by
  have one : localMatrix D w 1 = 1 := by simpa using central D w 1
  unfold IntegralAt
  rw [inv_one]
  change (∀ s, (localMatrix D w 1 *ᵥ _) s ∈ _) ↔ _
  rw [one, Matrix.one_mulVec]
  exact forall_congr' fun s => by
    rw [Function.comp_apply, mem_adicCompletionIntegers, ← valuedAdicCompletion_eq_valuation' w (v s)]
    rfl

/-- A denominator supported at the tested prime fails even at the identity. -/
theorem reject_inverse (w : Place D) (a : O D) (ha : a ≠ 0) (hw : a ∈ w.asIdeal)
    (s : BasisIndex D) : ¬IntegralAt D 1 (fun _ => a.val⁻¹) w := by
  intro h
  have le : w.valuation (E D) a.val⁻¹ ≤ 1 := (at_identity D _ w).mp h s
  have lt : w.valuation (E D) a.val < 1 :=
    (valuation_lt_one_iff_mem (K := E D) w a).mpr hw
  have nz : a.val ≠ 0 := fun eq => ha (RingOfIntegers.ext eq)
  have impossible := lt_of_le_of_lt (mul_le_of_le_one_right zero_le le) lt
  rw [← map_mul, mul_inv_cancel₀ nz, map_one] at impossible
  exact lt_irrefl _ impossible

open Lean

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``gaugeSource false mods
  for n in [``weightMap_field, ``weightMap_integral, ``local_mul, ``local_integral,
      ``local_field, ``local_clear, ``gauge_integral, ``gauge_translate, ``gauge_generator,
      ``transport_inside, ``integral_column, ``vector_height, ``vector_span] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in [``shortSource, ``generator_mem, ``Symmetric.generator_mem, ``Symmetric.shortSource] do
    if used.contains n then throwError "Unexpected alternate integrality proof {n}"
  for n in [``gaugeSource, ``gauge_free, ``gauge_rank, ``at_identity, ``reject_inverse] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified all-place integrality, the full-rank gauge lattice and the short source"

end Inequality.Ramification.Localize
end
