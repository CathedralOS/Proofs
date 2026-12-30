import Supply

open Lean in
run_meta do
  liftM <| Receive.declareModule [(4, `Transported.advance), (5, `Transported.separate_windows)]
    (include_str "windows/terms.json")
  liftM <| Receive.declareModule [(4, `Transported.keep), (5, `Transported.subtract_pair),
    (6, `Transported.conjugate_difference)] (include_str "conjugate/terms.json")
  for n in [`Transported.advance, `Transported.separate_windows, `Transported.keep,
      `Transported.subtract_pair, `Transported.conjugate_difference] do
    unless (← collectAxioms n).isEmpty do throwError "unexpected axioms in {n}"

-- Insert the splitting proof for the reference quadratic field.

namespace Direct
open Real New NumberField Ideal
open scoped nonZeroDivisors
noncomputable section

-- Insert the norm, level and disjoint window arguments.

-- Insert the level-prime statement and choose distinct window primes.
  choose left right hleft hright known using fun i => level_split P s (p i) (hp i) (h_mod i)
  obtain ⟨i, j, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ClassGroup.mk0 (left i)) (by simp [← classNumber.eq_1])
  have crossed := Transported.principal (Ideal (Integers P))⁰ (ClassGroup (Integers P))
    (· * ·) ClassGroup.mk0 (· * ·) 1 Eq
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm) (fun _ _ z => congrArg (· * z))
    (map_mul ClassGroup.mk0) (left i) (left j) (right j) same (known j)
  obtain ⟨x, norm⟩ := principal P _ crossed
  refine ⟨p i, p j, x, hinj.ne different, h_level i, h_level j, ?_⟩
  rw [norm, Submonoid.coe_mul, map_mul, hleft, hright, Nat.cast_mul]

open Lean in
run_meta do
  Rebuild.theoremWith ``New.Parameters.IsLargeScale.exists_isAdmissibleData
    ``New.Parameters.exists_prime_pair_norm ``pair `Direct.admissible
  Rebuild.theoremWith ``New.eventually_exists_data ``New.Parameters.IsLargeScale.exists_isAdmissibleData
    `Direct.admissible `Direct.records

open Lean in
run_meta do
  let original ← getConstInfo ``New.eventually_exists_data
  let revised ← getConstInfo ``records
  unless original.type == revised.type &&
      (← collectAxioms ``records) == #[`propext, `Classical.choice, `Quot.sound] do
    throwError "changed record statement or assumptions"
  IO.println "Checked direct splitting at the upstream existence statement."

end
end Direct
