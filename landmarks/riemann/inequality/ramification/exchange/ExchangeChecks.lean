import ExchangeBound
import Lean.Util.CollectAxioms

namespace Inequality.Divisibility.Minors
open Adic Matrix Finset
variable (v : Adic.Place)

-- Absolute determinants are unchanged by this replacement. A check
-- ignoring weights would incorrectly accept the more expensive column.
theorem weights_matter :
    let y : Bool → Vec 1 := fun _ _ => 1
    let w : Bool → ℝ := fun a => if a then 1 / 2 else 1
    let s : Fin 1 → Bool := fun _ => false
    value v (select y s).det = 1 ∧
      (∀ i a, value v ((select y s).updateCol i (y a)).det = 1) ∧
      ¬ Pivot v y w s := by
  intro y w s
  have det : value v (select y s).det = 1 := by simp [select, y]
  have same (i : Fin 1) (a) : value v ((select y s).updateCol i (y a)).det = 1 := by
    fin_cases i
    simp [y]
  refine ⟨det, same, fun h => ?_⟩
  have test := h.exchange 0 true
  rw [same 0 true, det] at test
  norm_num [s, w] at test

-- With a singular starting pair all single replacements can have
-- determinant zero, although the two coordinate columns have determinant one.
theorem need_positive :
    let y := augment (fun _ : Unit => (0 : Vec 2))
    let s : Fin 2 → Fin 2 ⊕ Unit := fun _ => .inr ()
    (∀ i a, value v ((select y s).updateCol i (y a)).det = 0) ∧
      value v (select y Sum.inl).det = 1 ∧ value v (select y s).det = 0 := by
  intro y s
  have zero : select y s = 0 := rfl
  refine ⟨fun i a => ?_, ?_, ?_⟩
  · rw [zero]
    fin_cases i <;> simp [det_fin_two]
  · unfold y
    rw [select_identity, det_one, map_one]
  · rw [zero, det_zero, map_zero]

open Lean in
run_cmd do
  for n in #[``Transported.exchange_entry, ``Transported.exchange_budget] do
    unless (← collectAxioms n).isEmpty do throwError "Unexpected axiom in {n}"
  for (n, target) in [(``exchange_iff, ``pivot_exists), (``exchange_iff, ``Pivot.paid),
      (``Pivot.paid, ``Transported.exchange_budget), (``Pivot.paid, ``Pivot.maximum),
      (``Pivot.maximum, ``Transported.exchange_entry), (``Pivot.maximum, ``scaled_det)] do
    let some body := (← getConstInfo n).value? (allowOpaque := true) | throwError "No body at {n}"
    unless body.getUsedConstantsAsSet.contains target do throwError "Missing edge from {n} to {target}"
  for n in #[``exchange_iff, ``weights_matter, ``need_positive] do
    let axioms ← collectAxioms n
    unless axioms.all #[``Classical.choice, ``propext, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axioms}"
  logInfo "Verified the weighted pivot criterion and both counterexamples"

end Inequality.Divisibility.Minors
