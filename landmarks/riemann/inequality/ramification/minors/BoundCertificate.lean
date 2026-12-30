import WeightedBound

noncomputable section
namespace Inequality.Divisibility.Minors
open Matrix Adic Module

variable {n s t : ℕ} {I : Type} (v : Adic.Place)

def allowance (r : Rates) (full : ℕ) := r.error (prime v) * full
def threshold (r : Rates) := (prime v : ℝ) ^ (r.error (prime v) - r.gain (prime v))

theorem feasible [Finite I] (r : Rates) (full : ℕ) (x : I → Vec n) :
    (∃ j : ℕ, (j : ℝ) ≤ allowance v r full ∧
      Fits v ((prime v : integers v) ^ j) (threshold v r) x) ↔
    Bound v ((prime v : integers v) ^ ⌊allowance v r full⌋₊) (threshold v r) x := by
  have positive : 0 < threshold v r := Real.rpow_pos_of_pos
    (by exact_mod_cast v.below.property.pos : 0 < (prime v : ℝ)) _
  rw [← criterion v positive]
  constructor
  · rintro ⟨j, small, A, cost, h⟩
    exact ⟨A, cost.trans (pow_dvd_pow _ (Nat.le_floor small)), h⟩
  · exact fun h => ⟨_, Nat.floor_le (mul_nonneg (r.nonnegative _) (Nat.cast_nonneg _)), h⟩

variable (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (f : Adic.Family t) (r : Rates) (full : ℕ)
    (raw : W.G → (Vec s →ₗ[ℂ] Vec t))

def evaluations (tests : Finset (Vec t →ₗ[ℂ] ℂ)) :
    W.G × ↥tests → Vec (finrank ℤ L) :=
  fun p i => p.2.val (raw p.1 (Colength.columns L i))

/-- One finite family detects every admissible twist at this place.
    Neither a clearing matrix nor a loss exponent is an input. -/
structure LocalTests where
  tests : Finset (Vec t →ₗ[ℂ] ℂ)
  detect : ∀ ξ, (prime v).Coprime (f.level ξ) →
    ∀ y, (∀ φ ∈ tests, value v (φ y) ≤ 1) → y ∈ f.atTwist v ξ
  minors : Bound v ((prime v : integers v) ^ ⌊allowance v r full⌋₊) (threshold v r)
    (evaluations L W raw tests)

variable {v L W f r full raw}

def LocalTests.certificate [Finite W.G] (h : LocalTests v L W f r full raw) :
    Colength.Certificate v L W f r full raw := by
  let can := (feasible v r full _).mpr h.minors
  let A := can.choose_spec.2.choose
  refine ⟨fun _ => ↑h.tests, h.detect, can.choose, can.choose_spec.1, A,
    can.choose_spec.2.choose_spec.1, ?_⟩
  intro i g ξ _ φ member
  simp only [map_sum, map_smul, smul_eq_mul]
  exact can.choose_spec.2.choose_spec.2 (g, ⟨φ, member⟩) i

end Inequality.Divisibility.Minors
end
