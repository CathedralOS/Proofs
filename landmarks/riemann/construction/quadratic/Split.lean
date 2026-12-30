import Field

-- @omega
#print axioms Transported.conjugate_difference

noncomputable section
open NumberField Ideal
namespace Quadratic.QuadField

variable (d : ℕ) [hd : Fact (d % 4 = 3)] [hdp : Fact d.Prime]

/-- Reciprocity only needs the residue class of the level prime at 4 and d. -/
lemma residue {p : ℕ} [Fact p.Prime] (four : p % 4 = 1) (one : p ≡ 1 [MOD d]) :
    ∃ r : ℕ, p ∣ r^2 + d := by
  have odd : d ≠ 2 := by have := hd.out; omega
  have square : IsSquare (d : ZMod p) := by
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one four odd,
        (ZMod.natCast_eq_natCast_iff ..).mpr one, Nat.cast_one]
    exact IsSquare.one
  have minus : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  obtain ⟨r, hr⟩ := minus.mul square
  refine ⟨r.val, (ZMod.natCast_eq_zero_iff ..).mp ?_⟩
  simp [sq, ← hr]

omit hdp in
lemma norm_nat (n : ℕ) : absNorm (span {(n : 𝓞 (QuadField d))}) = n^2 := by
  apply Nat.cast_injective (R := 𝓞 (QuadField d))
  rw [absNorm_span_eq_mul_star, star_natCast, Nat.cast_pow, sq]

/-- If (p) were prime, divisibility of the norm of r + √(-d) would force
p to divide 2√(-d). Its norm is 4d, which is coprime to p. -/
lemma not_prime {p : ℕ} (hp : p.Prime) (four : p % 4 = 1) (one : p ≡ 1 [MOD d]) :
    ¬ Prime (p : 𝓞 (QuadField d)) := by
  intro prime
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := residue d four one
  let a : 𝓞 (QuadField d) := ⟨sqrtNegD d, IsIntegral.of_pow two_pos (by
    rw [sqrtNegD_sq]
    exact (isIntegral_natCast _).neg)⟩
  have root : a ^ 2 = -(d : 𝓞 (QuadField d)) := by
    apply RingOfIntegers.ext
    rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, map_pow, map_neg, map_natCast]
    exact sqrtNegD_sq d
  have conj : star a = -a := RingOfIntegers.ext (star_sqrtNegD d)
  have norm : (p : 𝓞 (QuadField d)) ∣ (r + a) * star (r + a) := by
    rw [star_add, star_natCast, conj, ← sub_eq_add_neg, ← sq_sub_sq, root, sub_neg_eq_add]
    simpa using (Nat.cast_dvd_cast (α := 𝓞 (QuadField d)) hr)
  have fixed (x : 𝓞 (QuadField d)) (h : (p : 𝓞 (QuadField d)) ∣ x) :
      (p : 𝓞 (QuadField d)) ∣ star x := by
    obtain ⟨y, rfl⟩ := h
    rw [star_mul, star_natCast]
    exact dvd_mul_left _ _
  have gap := Transported.conjugate_difference _ (fun x => (p : 𝓞 (QuadField d)) ∣ x)
    star (· * ·) (· - ·) (fun _ _ _ h => (prime.dvd_or_dvd h).elim)
    fixed (fun x h => by simpa using fixed (star x) h) (fun _ _ => dvd_sub) _ norm
  have twice : (p : 𝓞 (QuadField d)) ∣ 2 * a := by
    rw [star_add, star_natCast, conj] at gap
    convert gap using 1
    ring
  have bound := map_dvd (Ideal.absNorm (S := 𝓞 (QuadField d)))
    (Ideal.span_singleton_dvd_span_singleton_iff_dvd.mpr twice)
  have value : absNorm (span {2 * a}) = 4 * d := by
    apply Nat.cast_injective (R := 𝓞 (QuadField d))
    rw [absNorm_span_eq_mul_star, star_mul, conj, star_ofNat, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination -4 * root
  rw [value, norm_nat] at bound
  have different : p ≠ d := by
    intro same
    subst p
    have := one.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d))
    exact hdp.out.not_dvd_one (Nat.modEq_zero_iff_dvd.mp this)
  rcases hp.dvd_mul.mp ((dvd_pow_self p two_ne_zero).trans bound) with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 4) h
    have := hp.one_lt
    omega
  · exact different ((Nat.prime_dvd_prime_iff_eq hp hdp.out).mp h)

/-- Each proper factor has norm p since the product has norm p². -/
theorem split {p : ℕ} (hp : p.Prime) (four : p % 4 = 1) (one : p ≡ 1 [MOD d]) :
    ∃ I J : Ideal (𝓞 (QuadField d)), absNorm I = p ∧ absNorm J = p ∧
      I * J = span {(p : 𝓞 (QuadField d))} := by
  let level := span {(p : 𝓞 (QuadField d))}
  have norm : absNorm level = p ^ 2 := norm_nat d p
  have proper : ¬ IsUnit level := by
    rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff, norm]
    exact ne_of_gt (one_lt_pow₀ hp.one_lt two_ne_zero)
  have nonzero : level ≠ ⊥ := by
    rw [Ne, ← absNorm_eq_zero_iff, norm]
    exact pow_ne_zero _ hp.ne_zero
  have composite : ¬ Irreducible level := by
    rw [irreducible_iff_prime, Ideal.prime_iff_isPrime nonzero,
        Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact not_prime d hp four one
  rw [irreducible_iff, and_iff_right proper] at composite
  push Not at composite
  obtain ⟨I, J, factor, left, right⟩ := composite
  rw [Ideal.isUnit_iff, ← absNorm_eq_one_iff] at left right
  rw [factor, map_mul, hp.mul_eq_prime_sq_iff left right] at norm
  exact ⟨I, J, norm.1, norm.2, factor.symm⟩

end Quadratic.QuadField
end
