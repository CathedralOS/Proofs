import AdeleConjugation
import FiniteTests
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Finite
open New NumberField
attribute [local instance] residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ} (D : @Data P (fields cutoff))

/-- Replacing the involution by the identity would pass the abstract StarRing
laws but fail the compatibility condition even on diagonal field elements. -/
theorem nontrivial_conjugation : ∃ x : E D, star (embed D x) ≠ embed D x := by
  have nonzero : (1 : A D) ≠ 0 := fun eq => one_not_mem D (eq.symm ▸ (J D).zero_mem)
  let _ : Nontrivial (A D) := ⟨1, 0, nonzero⟩
  by_contra! bad
  apply IsCMField.complexConj_ne_one (E D)
  apply AlgEquiv.ext
  intro x
  exact (embed D).injective ((star_embed D x).symm.trans (bad x))

open Lean in
run_cmd do
  for name in [``atCompletion_integral, ``adelicStar, ``star_integral, ``star_embed,
      ``star_insert, ``scalar_unitary, ``nontrivial_conjugation] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axioms}"
  logInfo "Checked finite-adele conjugation, level scalars and nonidentity"

end Quadratic.Level.Finite
