import SweepWitness
import Lean.Util.CollectAxioms

namespace Inequality.Divisibility.Minors
open Matrix Adic Lean

private def duplicate : Unit → Vec 1 := fun _ _ => 1

/-- Skipping even a single position may give a false budget approval.
    The coordinate and probe have the same entries, but different costs. -/
theorem must_visit (v : Adic.Place) :
    let y := augment duplicate
    let w : Fin 1 ⊕ Unit → ℝ := weight (1 / 2)
    value v (select y Sum.inl).det ≤ (∏ i : Fin 1, w (.inl i)) ∧
      ¬ affordable v (1 / 2) duplicate 1 := by
  intro y w
  constructor
  · unfold y
    rw [select_identity, det_one, map_one]
    exact le_of_eq (Finset.prod_eq_one (fun _ _ => rfl)).symm
  · intro ok
    have full := (fits_iff v _ _ _ (by norm_num)).mpr ok
    have cheap := necessary v (by norm_num : (0 : ℝ) ≤ 1 / 2) full (fun _ => .inr ())
    simp only [Subring.coe_one, one_mul, det_fin_one, Fin.prod_univ_one] at cheap
    change value v 1 ≤ (1 : ℝ) / 2 at cheap
    norm_num at cheap

/-- In dimension zero the empty traversal pays for the empty determinant. -/
theorem empty_rank (v : Adic.Place) :
    affordable v 1 (fun _ : Empty => (0 : Vec 0)) 1 := by
  simp [affordable, det_isEmpty]

run_cmd do
  unless (← collectAxioms ``Transported.preserve_entry).isEmpty do
    throwError "Unexpected axiom in preserve_entry"
  for n in #[``settleColumn, ``sweep, ``single_budget, ``fits_iff,
      ``Metrics.Tower.Auxiliary.budget_iff, ``must_visit, ``empty_rank] do
    unless (← collectAxioms n).all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms in {n}"
  for (src, dst) in [(``Metrics.Tower.Auxiliary.budget_iff, ``single_budget),
      (``single_budget, ``computed_pivot), (``computed_pivot, ``pivot_of_cover),
      (``pivot_of_cover, ``sweep), (``sweep, ``settleColumn), (``settleColumn, ``Settled.preserve),
      (``Settled.preserve, ``correction), (``Settled.preserve, ``Transported.preserve_entry)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true) | throwError "No body for {src}"
    unless body.getUsedConstantsAsSet.contains dst do throwError "Missing edge from {src} to {dst}"
  logInfo "Verified a single pass and an example where skipping one position fails"

end Inequality.Divisibility.Minors
