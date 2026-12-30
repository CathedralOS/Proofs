import FromResidues
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal

noncomputable section
namespace Quadratic.Level
open New NumberField Module Polynomial IsCyclotomicExtension

local instance residueClass (P : Parameters) : Fact (P.d % 4 = 3) := by
  have : 8 ∣ 2 * (P.d + 1) :=
    ((by decide : 8 ∣ 18480).trans P.dvd_q₀).trans P.q₀_dvd_and_not_dvd.1
  exact ⟨by omega⟩

theorem coprime (P : Parameters) (s : ℕ) : (P.q₁ s).Coprime P.d := by
  have hq : P.q₀.Coprime P.d := by
    rw [Nat.coprime_comm, P.d_prime.coprime_iff_not_dvd]
    intro bad
    rcases P.d_prime.dvd_mul.mp (bad.trans P.q₀_dvd_and_not_dvd.1) with h | h
    · have := (Nat.prime_dvd_prime_iff_eq P.d_prime Nat.prime_two).mp h
      have := (Fact.out : P.d % 4 = 3)
      omega
    · exact P.d_prime.not_dvd_one ((Nat.dvd_add_right dvd_rfl).mp h)
  exact hq.mul_left (((hq.of_dvd_left P.three_dvd_q₀).pow_left _).mul_left
    ((hq.of_dvd_left P.two_dvd_q₀).pow_left _))

-- Irreducibility over the larger cyclotomic field descends along the
-- Gauss-sum embedding of the quadratic base.
theorem irreducible (d q : ℕ) [Fact (d % 4 = 3)] [Fact d.Prime] [NeZero q]
    (cop : q.Coprime d) : Irreducible (cyclotomic q (QuadField d)) := by
  let M := CyclotomicField d ℚ
  have : NeZero (d : ℚ) := ⟨Nat.cast_ne_zero.mpr (Fact.out : d.Prime).ne_zero⟩
  have : IsCyclotomicExtension {d} ℚ M := CyclotomicField.isCyclotomicExtension _ _
  let L := CyclotomicField q M
  have root := zeta_spec q M L
  have other := (zeta_spec d ℚ M).map_of_injective (algebraMap M L).injective
  have large : d.totient * q.totient ≤ d.totient * Module.finrank M L := by
    rw [← IsCyclotomicExtension.Rat.finrank d M, finrank_mul_finrank,
      IsCyclotomicExtension.Rat.finrank d M, mul_comm, ← Nat.totient_mul cop, ← cop.lcm_eq_mul]
    exact root.lcm_totient_le_finrank other (cyclotomic.irreducible_rat (by simp [NeZero.pos]))
  have dim : Module.finrank M L = (minpoly M (zeta q M L)).natDegree := by
    simp [(root.powerBasis M).finrank]
  have assoc : Associated (minpoly M (zeta q M L)) (cyclotomic q M) := by
    apply associated_of_dvd_of_natDegree_le (minpoly.dvd_iff.2 (aeval_zeta ..)) (cyclotomic.monic ..).ne_zero
    rw [natDegree_cyclotomic, ← dim]
    exact Nat.le_of_mul_le_mul_left large (Nat.totient_pos.2 (NeZero.pos d))
  let ι := QuadField.embOfPrimitiveRoot d (zeta_spec d ℚ M)
  refine (cyclotomic.monic q (QuadField d)).isPrimitive.irreducible_of_irreducible_map_of_injective
    (φ := ι.toRingHom) ι.injective ?_
  simpa using assoc.irreducible (minpoly.irreducible (.of_finite M _))

variable {F : Construction.Fields} {P : Parameters} (D : @Data P F)

abbrev E := Tower P.d (P.q₁ D.towerExp)

theorem degree : Module.finrank ℚ (E D) = 2 * D.f := by
  rw [← finrank_mul_finrank ℚ (QuadField P.d) (E D), QuadField.finrank_eq_two,
    IsCyclotomicExtension.finrank (E D) (irreducible _ _ (coprime P D.towerExp))]
  exact congrArg (2 * ·) (ZMod.card_units_eq_totient _).symm

end Quadratic.Level
end
