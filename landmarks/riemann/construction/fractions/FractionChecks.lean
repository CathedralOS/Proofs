import FractionScaling
import Lean.Util.CollectAxioms

namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

-- A nonidentity residue can be presented by two nonzero integers both
-- divisible by N. Dropping invertibility from reduce_kernel is unsound.
theorem bad_denominator :
    ∃ (z : fractions D) (a b : O D), b ≠ 0 ∧ z.val.val * b.val = a.val ∧
      a - b ∈ modulus D ∧ reduce D z ≠ 1 := by
  have prime : (level D).Prime := @Data.N_prime P (fields cutoff) D
  have four : 4 ∣ P.q₂ (@Data.towerExp P (fields cutoff) D) ^ 2 :=
    ((((by decide : 4 ∣ 18480).trans P.dvd_q₀).mul_right P.d).trans
      (dvd_pow_self _ (by omega : @Data.towerExp P (fields cutoff) D + 6 ≠ 0))).trans
        (dvd_pow_self _ two_ne_zero)
  have congruence : level D ≡ 1 [MOD 4] :=
    (@Data.N_modEq_one_q₂_sq P (fields cutoff) D).of_dvd four
  have positive : 0 < size D := Fintype.card_pos
  let i : Fin (size D) := ⟨0, positive⟩
  obtain ⟨x, z, hx, hy, eq, _, order⟩ := fraction_scaling D i
  have notOne : x - star x ∉ primeAt D i := by
    intro h
    have small := Nat.le_of_dvd (by decide : 0 < 1) ((order 1).mp (by simpa using h))
    have := prime.two_le
    unfold Nat.ModEq at congruence
    omega
  have nz : (star x).val ≠ 0 := numerator_ne_zero D _ hy
  have e : z.val.val * (star x).val = x.val := by
    rw [eq]
    exact div_mul_cancel₀ _ nz
  let n : O D := level D
  refine ⟨z, x * n, star x * n, ?_, ?_, ?_, ?_⟩
  · exact mul_ne_zero (fun h => nz (by rw [h]; rfl)) (Nat.cast_ne_zero.mpr prime.ne_zero)
  · change z.val.val * ((star x).val * n.val) = x.val * n.val
    rw [← mul_assoc, e]
  · rw [← sub_mul]
    exact (modulus D).mul_mem_left _ (subset_span (Set.mem_singleton _))
  · intro h
    apply notOne
    apply (residue_iff D z x (star x) e hy i).mp
    change residueUnits D (reduce D z) i = 1
    rw [h, map_one]
    rfl

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.cross_fraction).isEmpty do
    throwError "Unexpected axioms in saved cross-multiplication"
  for name in [``globalNorm, ``reduce, ``reduce_kernel, ``lift_fraction, ``toResidues_surjective,
      ``fractionQuotient, ``fraction_scaling, ``bad_denominator] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  let env ← getEnv
  let mut pending := #[``fractionQuotient]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    unless #[`Fractions, `FractionMap, `LiftFraction, `FractionScaling, `ResidueUnits, `SplitUnits].contains
        env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in [``Transported.cross_fraction, ``reduce, ``present, ``norm_eq, ``split_lift,
      ``Transported.norm_coordinate, ``residueUnits, ``toResidues_surjective, ``lift_fraction] do
    unless seen.contains name do throwError "Missing proof path to {name}"
  logInfo "Verified norm-one fractions, reduction and lifting, kernel and negative control"

end Quadratic.Level
