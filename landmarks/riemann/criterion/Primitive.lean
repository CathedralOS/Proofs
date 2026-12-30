/- check.py supplies the pinned propositions, translated Omega applications
   and the independent target Reflection.PrimitiveBound. -/
namespace Criterion

open DirichletCharacter Filter New

private theorem coprimeClass (q : ℕ) [NeZero q] :
    Nat.Coprime (18480 * q / 2 - 1) (18480 * q) := by
  have hq := NeZero.pos q
  let a := 18480 * q / 2 - 1
  have h : Nat.Coprime a 2 := (Nat.odd_iff.mpr (by unfold a; omega)).coprime_two_right
  have e : 2 * (a + 1) = 18480 * q := by unfold a; omega
  have both := h.mul_right (show Nat.Coprime a (a + 1) by simp)
  rw [e] at both
  exact both

theorem primitive (estimate : OneSided) (criterion : ZeroCriterion) :
    Reflection.PrimitiveBound := by
  intro q _ χ _ s above below zero
  obtain ⟨β, lower, upper⟩ := exists_between above
  let Q := 18480 * q
  let D := Q / 2 - 1
  let ε := β - 1 / 2
  have e : -1 / 2 + ε = β - 1 := by unfold ε; ring
  have divides : q ∣ Q := dvd_mul_left q 18480
  refine Transported.exclude_zero Nat.Primes ℝ (-1 / 2 + ε) (β - 1)
    (fun d => (d : ℕ) ≡ D [MOD Q])
    (fun d t => ∀ᶠ x : ℝ in atTop, primeRemainder d Q x ≤ x ^ t)
    (s.re < 1) (s ≠ 1) (χ.LFunction s = 0) ((χ.changeLevel divides).LFunction s = 0)
    False ?_ ?_ ?_ ?_ ?_ below zero
  · exact fun test h => e ▸ h
  · exact fun d hd => estimate (dvd_mul_right 18480 q) hd (sub_pos.mpr lower)
  · intro bounds away
    have hq := NeZero.pos q
    exact criterion (by omega) (by omega) (coprimeClass q)
      lower bounds _ away upper
  · exact fun h eq => h.ne (by rw [eq, Complex.one_re])
  · intro away hz
    rw [LFunction_changeLevel _ χ (.inr away), hz, zero_mul]

end Criterion

theorem Criterion.endpoints (estimate : New.OneSided) (criterion : New.ZeroCriterion) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Reflection.endpoints (Criterion.primitive estimate criterion)

#print axioms Transported.change_exponent
#print axioms Transported.exclude_zero
#print axioms Criterion.primitive
#print axioms Criterion.endpoints
