import Direct
import Sphere

/-!
Carry both replacements into the original eventual existence theorem.
The proof of Direct.admissible already uses Direct.pair.
-/
open Lean

namespace Combined

run_meta do
  Rebuild.theoremWith ``New.exists_three_term_free ``New.eq_of_add_mul_eq_of_sum_sq_eq
    ``New.sphereOmega `Combined.free
  Rebuild.theoremWith ``New.Parameters.exists_large_isSparse ``New.exists_three_term_free
    `Combined.free `Combined.large
  Rebuild.theoremWith ``New.Parameters.exists_isSparse ``New.Parameters.exists_large_isSparse
    `Combined.large `Combined.sparse
  Rebuild.theoremWith ``New.Parameters.exists_isSparse_of_ranks ``New.Parameters.exists_isSparse
    `Combined.sparse `Combined.ranks
  Rebuild.theoremWith ``Direct.admissible ``New.Parameters.exists_isSparse_of_ranks
    `Combined.ranks `Combined.admissible
  Rebuild.theoremWith ``Direct.records ``Direct.admissible
    `Combined.admissible `Combined.records

run_meta do
  let original ← getConstInfo ``New.eventually_exists_data
  let result ← getConstInfo ``records
  unless original.type == result.type && original.levelParams == result.levelParams do
    throwError "changed the upstream record statement"
  let .thmInfo step ← getConstInfo ``admissible | throwError "expected admissibility proof"
  let used := step.value.getUsedConstantsAsSet
  unless used.contains ``Direct.pair && used.contains ``ranks do
    throwError "missing a replacement in the admissibility proof"
  unless (← collectAxioms ``records) == #[`propext, `Classical.choice, `Quot.sound] do
    throwError "unexpected axioms in the combined proof"
  IO.println "Rechecked admissible records with both replacements."

end Combined
