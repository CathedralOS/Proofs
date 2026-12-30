import LevelScaling
import Lean.Util.CollectAxioms

namespace Quadratic.Level
open New NumberField Ideal Inequality.Ramification.Residues
attribute [local instance] residueClass

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

theorem size_normOne : Nat.card (normOne D) = (level D - 1) ^ size D := by
  rw [Nat.card_congr (residueUnits D).toEquiv, UnitsAt, Nat.card_pi]
  simp only [Nat.card_units, card, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

-- Forgetting the norm condition destroys injectivity even on units.
theorem missingNorm :
    ∃ u : (ModN D)ˣ, (twoSides D u).1 = 1 ∧ u ≠ 1 ∧ u ∉ normOne D := by
  have prime : (level D).Prime := @Data.N_prime P (fields cutoff) D
  have four : 4 ∣ P.q₂ (@Data.towerExp P (fields cutoff) D) ^ 2 :=
    ((((by decide : 4 ∣ 18480).trans P.dvd_q₀).mul_right P.d).trans
      (dvd_pow_self _ (by omega : @Data.towerExp P (fields cutoff) D + 6 ≠ 0))).trans (dvd_pow_self _ two_ne_zero)
  have congruence : level D ≡ 1 [MOD 4] :=
    (@Data.N_modEq_one_q₂_sq P (fields cutoff) D).of_dvd four
  have big : 2 < level D := by
    have := prime.two_le
    unfold Nat.ModEq at congruence
    omega
  have positive : 0 < size D := Fintype.card_pos
  let i : Fin (size D) := ⟨0, positive⟩
  let v := place (residue D) i (unit (residue D) (card D) i)
  have hv : v ≠ 1 := by
    intro h
    have o : orderOf v = level D - 1 :=
      orders (residue D) (card D) _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    rw [h, orderOf_one] at o
    omega
  let w : (LocalRingProduct D)ˣ := MulEquiv.piUnits.symm v
  have hw : w ≠ 1 := fun h => hv (MulEquiv.piUnits.symm.injective
    (h.trans (map_one MulEquiv.piUnits.symm).symm))
  obtain ⟨u, hu⟩ := (twoSides D).surjective (1, w)
  refine ⟨u, congrArg Prod.fst hu, ?_, ?_⟩
  · intro h
    rw [h, map_one] at hu
    exact hw (congrArg Prod.snd hu.symm)
  · intro h
    have norm := (Split.member _ _ (swap_units D) u).mp h
    rw [hu] at norm
    exact hw ((one_mul w).symm.trans norm)

open Lean in
run_cmd do
  unless (← collectAxioms ``Transported.norm_coordinate).isEmpty do
    throwError "Unexpected axioms in Omega's coordinate argument"
  for name in [``residueUnits, ``lift, ``kernel_iff, ``scaling, ``missingNorm, ``size_normOne] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  let env ← getEnv
  let mut pending := #[``kernel_iff]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    unless #[`LevelCRT, `Coordinate, `SplitUnits, `ResidueUnits, `Representatives].contains
        env.header.moduleNames[i.toNat]! do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in [``Transported.norm_coordinate, ``Split.injective, ``Split.surjective, ``residueUnits,
      ``decompose, ``localCRT, ``intersect, ``coprime_pair, ``conjugate_iff] do
    unless seen.contains name do throwError "Missing proof path to {name}"
  logInfo "Checked both CRTs, norm-one projection and kernel, including saved Omega cancellation"

end Quadratic.Level
