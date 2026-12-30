import New.Reduction.Data.Existence
import Receive
import Rebuild

/-!
The collision argument specializes the saved Omega term to nonzero ideals.
The class number, finite places and later callers come from grh-lean.
Adapted from New/Reduction/Data/Existence.lean, lines 272–285, in the
pinned readable edition. Copyright 2026 Anthropic, PBC. Apache-2.0.
-/

open Lean in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.principal)] (include_str "terms.json")
  unless (← collectAxioms `Transported.principal).isEmpty do
    throwError "the saved principality proof used an axiom"

namespace Supply
open New
open NumberField ClassGroup

/-- Among h+1 pairs with principal diagonal products, find a principal
product off the diagonal. The two left ideals have the same class. -/
theorem offDiagonal {K : Type*} [Field K] [NumberField K]
    {I J : Fin (classNumber K + 1) → FinPlace K}
    (diagonal : ∀ i : Fin (classNumber K + 1), ((I i).asIdeal * (J i).asIdeal).IsPrincipal) :
    ∃ i j : Fin (classNumber K + 1), i ≠ j ∧ ((I i).asIdeal * (J j).asIdeal).IsPrincipal := by
  let ideal (v : FinPlace K) : nonZeroDivisors (Ideal (𝓞 K)) :=
    ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  obtain ⟨i, j, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => mk0 (ideal (I i))) (by simp [← classNumber.eq_1])
  have known : mk0 (ideal (I j) * ideal (J j)) = 1 :=
    (mk0_eq_one_iff (ideal (I j) * ideal (J j)).property).mpr (diagonal j)
  have crossed := Transported.principal (nonZeroDivisors (Ideal (𝓞 K))) (ClassGroup (𝓞 K))
    (· * ·) mk0 (· * ·) 1 Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm) (fun _ _ z => congrArg (· * z))
    (map_mul mk0) (ideal (I i)) (ideal (I j)) (ideal (J j)) same known
  exact ⟨i, j, different, (mk0_eq_one_iff (ideal (I i) * ideal (J j)).property).mp crossed⟩

open Lean

private def needsPrincipal (name : Name) : CoreM Unit := do
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem for {name}"
  unless info.value.getUsedConstantsAsSet.contains ``Transported.principal do
    throwError "missing principality step in {name}"

run_meta do
  needsPrincipal ``offDiagonal
  -- The original theorem has the same type and bypasses the Omega step.
  try
    needsPrincipal ``New.exists_ne_isPrincipal_mul
    throwError "accepted the original proof"
  catch e =>
    unless (← e.toMessageData.toString) == "missing principality step in New.exists_ne_isPrincipal_mul" do
      throw e
  Rebuild.theoremWith ``New.Parameters.exists_prime_pair_norm ``New.exists_ne_isPrincipal_mul
    ``offDiagonal `Supply.primePair
  Rebuild.theoremWith ``New.Parameters.IsLargeScale.exists_isAdmissibleData
    ``New.Parameters.exists_prime_pair_norm `Supply.primePair `Supply.admissible
  Rebuild.theoremWith ``New.eventually_exists_data ``New.Parameters.IsLargeScale.exists_isAdmissibleData
    `Supply.admissible `Supply.records

run_meta do
  let a ← getConstInfo ``records
  let b ← getConstInfo ``New.eventually_exists_data
  unless a.type == b.type && a.levelParams == b.levelParams do throwError "changed supply statement"
  unless (← collectAxioms ``records) == #[`propext, `Classical.choice, `Quot.sound] do
    throwError "unexpected assumptions in the record construction"
  IO.println "Rechecked the prime pair, admissibility and eventual existence."

end Supply
