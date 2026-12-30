open New NumberField Ideal

namespace Comparison

variable (d p : ℕ) [PrimeSevenModEight d] (hp : p.Prime) (four : p % 4 = 1)
    (one : p ≡ 1 [MOD d])

def Statement (d p : ℕ) [PrimeSevenModEight d] : Prop :=
  ∃ I J : Ideal (𝓞 (QuadField d)), absNorm I = p ∧ absNorm J = p ∧
      I * J = span {(p : 𝓞 (QuadField d))}

include hp four one

theorem viaPlaces : Statement d p := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨I, hI⟩ := New.FinPlace.exists_natCast_mem (QuadField d) p
  have norm : I.q = p := by
    rw [QuadField.q_eq_iff_chiK_ne_neg_one I hI]
    simp [chiK, (ZMod.natCast_eq_natCast_iff ..).mpr one]
  obtain ⟨J, -, ⟨-, inert⟩ | ⟨left, right, both⟩⟩ := QuadField.prime_inert_or_eq_mul I hI
  · nlinarith only [norm, inert, hp.one_lt]
  · exact ⟨I.asIdeal, J.asIdeal, left, right, both.symm⟩

theorem direct : Statement d p := QuadField.split d hp four one

#print axioms viaPlaces
#print axioms direct
end Comparison
