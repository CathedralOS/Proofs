import LevelDegree

noncomputable section
namespace Quadratic.Level
open New NumberField Ideal IsCyclotomicExtension

theorem split {p n : ℕ} [Fact p.Prime] [NeZero n]
    {K : Type} [Field K] [NumberField K] (ι : K →ₐ[ℚ] CyclotomicField n ℚ)
    (congruence : p ≡ 1 [MOD n]) (I : Ideal (𝓞 K)) [I.IsPrime] (contains : (p : 𝓞 K) ∈ I) :
    I.ramificationIdx ℤ = 1 ∧ absNorm I = p := by
  let L := CyclotomicField n ℚ
  let : Algebra K L := ι.toAlgebra
  have : IsCyclotomicExtension {n} ℚ L := CyclotomicField.isCyclotomicExtension _ _
  have prime := (Fact.out : p.Prime)
  have cop : p.Coprime n := congruence.gcd_eq.trans (Nat.gcd_one_left _)
  have nd : ¬ p ∣ n := prime.coprime_iff_not_dvd.mp cop
  have : I.LiesOver (span {(p : ℤ)}) :=
    (liesOver_span_iff Ideal.IsPrime.ne_top' (Nat.prime_iff_prime_int.mp prime)).mpr (by simpa using contains)
  obtain ⟨⟨J, hJ, above⟩⟩ := I.nonempty_primesOver (S := 𝓞 L)
  have : J.LiesOver (span {(p : ℤ)}) := Ideal.LiesOver.trans J I _
  have unram := IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p L J nd
  have residue := IsCyclotomicExtension.Rat.inertiaDeg_eq_of_not_dvd p L J nd
  rw [Ideal.ramificationIdx_tower I J] at unram
  rw [Ideal.inertiaDeg_tower I J, (ZMod.natCast_eq_natCast_iff ..).mpr congruence,
    Nat.cast_one, orderOf_one] at residue
  rw [← Ideal.pow_inertiaDeg p I, Nat.eq_one_of_mul_eq_one_right residue, pow_one]
  exact ⟨Nat.eq_one_of_mul_eq_one_right unram, rfl⟩

end Quadratic.Level
end
