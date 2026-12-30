/- check.py supplies the pinned propositions, translated Omega applications
   and the independent target Reflection.PrimitiveBound. -/
namespace Criterion

open DirichletCharacter Filter New

theorem common_divides_remainder {g d b m a r : ℕ}
    (equation : d * b = m * a + r) (left : g ∣ d) (right : g ∣ m) : g ∣ r :=
  Transported.common_divides_remainder ℕ (· + ·) (· * ·) Eq (g ∣ ·)
    (fun _ y h => Nat.dvd_mul_right_of_dvd h y)
    (fun _ _ e h => e ▸ h)
    (fun _ _ hx => (Nat.dvd_add_right hx).mp)
    d b m a r equation left right

private theorem coprimeClass (q : ℕ) [NeZero q] :
    Nat.Coprime (18480 * q / 2 - 1) (18480 * q) := by
  have hq := NeZero.pos q
  let a := 4620 * q - 1
  let D := 18480 * q / 2 - 1
  let Q := 18480 * q
  have hd : (a + a).succ = D := by unfold a D; omega
  have hq' : D.succ + D.succ = Q := by unfold D Q; omega
  have identity := OmegaProofs.oddSquare a
  rw [hd, hq'] at identity
  change D.gcd Q = 1
  apply Nat.eq_one_of_dvd_one
  exact common_divides_remainder identity (Nat.gcd_dvd_left D Q) (Nat.gcd_dvd_right D Q)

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

#print axioms Transported.common_divides_remainder
#print axioms Transported.change_exponent
#print axioms Transported.exclude_zero
#print axioms Criterion.primitive
#print axioms Criterion.endpoints

theorem Criterion.fromInteger (integer : New.IntegerEstimate)
    (criterion : New.ZeroCriterion) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.endpoints (Estimate.oneSided integer Estimate.floorDifference) criterion

#print axioms Criterion.fromInteger

/-- The existence and main inequality hypotheses must use the same admissibility
predicate. No number-field construction of such a predicate is assumed implicitly. -/
theorem Criterion.fromScales (A : Estimate.Admissible)
    (data : Estimate.Existence A) (star : Estimate.Star A)
    (weighted : Estimate.WeightedPNT) (criterion : New.ZeroCriterion) :
    RiemannHypothesis ∧ RiemannZetaZerosOnLine ∧ DirichletLNonvanishingRightOfHalf ∧
    DirichletLZerosOnLine ∧ PrimitiveDirichletLZerosOnLine :=
  Criterion.fromInteger (Estimate.integer data star weighted) criterion

#print axioms Criterion.fromScales
