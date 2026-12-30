import Minimum

namespace Poincare.Width.Scalar
open Set Filter
open scoped Topology
noncomputable section

/-- Values in a three-dimensional orthonormal frame. -/
theorem trace_bound (A : Fin 3 → Fin 3 → ℝ) :
    (∑ i, A i i)^2 ≤ 3 * ∑ i, ∑ j, (A i j)^2 := by
  have diag : (∑ i, (A i i)^2) ≤ ∑ i, ∑ j, (A i j)^2 :=
    Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => (A i j)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left diag (by norm_num : (0:ℝ) ≤ 3))
  simp only [Fin.sum_univ_three]
  nlinarith [sq_nonneg (A 0 0 - A 1 1), sq_nonneg (A 1 1 - A 2 2),
    sq_nonneg (A 0 0 - A 2 2)]

variable {X : Type*} {F : ℝ → X → ℝ} {t : ℝ} {x : X}

/-- Scalar evolution written in a frame. The second differences are
    taken at fixed time. A geometric instantiation can use geodesics
    through x in the three frame directions. -/
def EquationAt (F : ℝ → X → ℝ) (t : ℝ) (x : X) : Prop :=
  ∃ (rate : ℝ) (ric : Fin 3 → Fin 3 → ℝ) (curve : Fin 3 → ℝ → X) (second : Fin 3 → ℝ),
    HasDerivWithinAt (fun s => F s x) rate (Iic t) t ∧
    F t x = ∑ i, ric i i ∧
    (∀ i, curve i 0 = x ∧
      Tendsto (fun h => (F t (curve i h) + F t (curve i (-h)) - 2 * F t x) / h^2)
        (𝓝[>] 0) (𝓝 (second i))) ∧
    rate = (∑ i, second i) + 2 * ∑ i, ∑ j, (ric i j)^2

theorem EquationAt.minimum (equation : EquationAt F t x) : AtMinimum F t x := by
  intro _ low
  obtain ⟨d, ric, curve, second, h, tr, diff, law⟩ := equation
  have lap : 0 ≤ ∑ i, second i := by
    apply Finset.sum_nonneg
    intro i _
    apply ge_of_tendsto (diff i).2
    exact Eventually.of_forall fun r =>
      div_nonneg (by linarith [low (curve i r), low (curve i (-r))]) (sq_nonneg r)
  refine ⟨d, h, ?_⟩
  rw [law, tr]
  linarith [trace_bound ric]

/-- The factor 3 is sharp on a scalar multiple of the identity. -/
example : ¬ ∀ A : Fin 3 → Fin 3 → ℝ,
    (∑ i, A i i)^2 ≤ 2 * ∑ i, ∑ j, (A i j)^2 := by
  intro wrong
  have h := wrong (fun i j => if i = j then 1 else 0)
  norm_num [Fin.sum_univ_three] at h

end
end Poincare.Width.Scalar


namespace Poincare.Width.Scalar
open Lean Set

-- A negative constant satisfies continuity and the initial comparison,
-- but needs a positive time derivative to keep up with the barrier.
theorem constant_fails :
    ∃ F : ℝ → Unit → ℝ, Continuous (fun p : ℝ × Unit => F p.1 p.2) ∧
      (∀ x, floorAt 1 0 ≤ F 0 x) ∧ F 1 () < floorAt 1 1 :=
  ⟨fun _ _ => -3 / 2, continuous_const, by intro; norm_num [floorAt], by norm_num [floorAt]⟩

-- An empty spatial type requires no choice of a minimizing point.
example (F : ℝ → Empty → ℝ) (c : ℝ) (hc : 0 < c) :
    ∀ x, floorAt c 1 ≤ F 1 x :=
  fun x => slab (a := 0) (F := F) hc le_rfl (fun p => p.2.elim)
    (fun _ _ x => x.elim) (fun x => x.elim) x zero_le_one

run_cmd do
  for n in [``slab, ``EquationAt.minimum, ``constant_fails] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axiom in {n}"
  for (src, dst) in [(``slab, ``left_rate),
      (``slab, ``derivative), (``EquationAt.minimum, ``trace_bound)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare.Width.Scalar
