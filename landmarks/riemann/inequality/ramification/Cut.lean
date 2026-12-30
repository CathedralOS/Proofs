import Differences
import Level

noncomputable section
namespace Inequality.Ramification
open Module LinearMap Short New

variable {S : Type} [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

private theorem productLoss (A B : End ℂ S) :
    finrank ℂ (ker (A * B)) ≤ finrank ℂ (ker A) + finrank ℂ (ker B) := by
  have h : Module.rank ℂ ((ker A).comap B) ≤ Module.rank ℂ (ker A) + Module.rank ℂ (ker B) := by
    simpa only [Cardinal.lift_id] using B.lift_rank_comap_le (ker A)
  simp only [← finrank_eq_rank] at h
  rw [End.mul_eq_comp, ker_comp]
  exact_mod_cast h

-- Count the possible loss one action at a time. This estimate does
-- not require the fixed spaces for different actions to be disjoint.
theorem loss {r : ℕ} [NeZero r] (actions : List (End ℂ S))
    (charts : ∀ A ∈ actions, Orbit r A) :
    r * finrank ℂ (ker (differences actions)) ≤ actions.length * finrank ℂ S := by
  induction actions with
  | nil =>
    rw [show differences ([] : List (End ℂ S)) = LinearMap.id by rfl, ker_id]
    simp
  | cons A rest ih =>
    rw [show differences (A :: rest) = (1 - A) * differences rest by simp [differences]]
    have step := productLoss (1 - A) (differences rest)
    refine (Nat.mul_le_mul_left r step).trans ?_
    rw [Nat.mul_add, List.length_cons, Nat.succ_mul, add_comm _ (finrank ℂ S)]
    exact Nat.add_le_add (charts A (by simp)).fixedDimension
      (ih fun C h => charts C (List.mem_cons_of_mem _ h))

variable {s : ℕ} {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  {cut : Vec s →ₗ[ℂ] S}

/-- The restriction is specified by its equations in the full space. -/
structure Cut (D : @Data P fields) (cut : Vec s →ₗ[ℂ] S) where
  actions : List (End ℂ S)
  count : actions.length ≤ D.f
  charts : ∀ A ∈ actions, Orbit (D.N - 1) A
  commute : ∀ A ∈ actions, ∀ B ∈ actions, Commute A B
  equations : ∀ x, x ∈ range cut ↔ ∀ A ∈ actions, cycleSum (D.N - 1) A x = 0

omit [FiniteDimensional ℂ S] in
theorem Cut.range_eq (c : Cut D cut) : range (differences c.actions) = range cut := by
  let _ : NeZero (D.N - 1) := ⟨Nat.sub_ne_zero_of_lt D.N_prime.one_lt⟩
  ext x
  exact (image c.actions c.commute (fun A h => (c.charts A h).period) x).trans
    (c.equations x).symm

theorem Cut.codim (c : Cut D cut) (hl : 45 ≤ D.logB) :
    (finrank ℂ S : ℝ) - s ≤ (D.b ^ 8)⁻¹ * finrank ℂ S := by
  let _ : NeZero (D.N - 1) := ⟨Nat.sub_ne_zero_of_lt D.N_prime.one_lt⟩
  have l := (loss c.actions c.charts).trans (Nat.mul_le_mul_right _ c.count)
  have nullity := (differences c.actions).finrank_range_add_finrank_ker
  rw [c.range_eq] at nullity
  have width : finrank ℂ (range cut) ≤ s := by simpa [Vec] using cut.finrank_range_le
  have dropped : finrank ℂ S ≤ s + finrank ℂ (ker (differences c.actions)) :=
    nullity.symm.le.trans (Nat.add_le_add_right width _)
  have positive : 0 < ((D.N - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt D.N_prime.one_lt
  calc
    _ ≤ (finrank ℂ (ker (differences c.actions)) : ℝ) := by
      rw [sub_le_iff_le_add, add_comm]
      exact_mod_cast dropped
    _ ≤ (D.f : ℝ) / (D.N - 1 : ℕ) * finrank ℂ S := by
      rw [div_mul_eq_mul_div, le_div_iff₀ positive, mul_comm]
      exact_mod_cast l
    _ ≤ _ := mul_le_mul_of_nonneg_right (fraction D hl) (Nat.cast_nonneg _)

end Inequality.Ramification
end
