import AdjointStar
import ChainControl
import Lean.Util.CollectAxioms

namespace Quadratic.Level.Adjoint

/-- The finite square-zero extension witnesses the necessity of a ring hypothesis. -/
theorem no_primitive : ¬ ∃ ψ : AddChar Control.R ℂ, ψ.IsPrimitive := by
  rintro ⟨ψ, h⟩
  have : Finite Control.R := inferInstanceAs (Finite (Control.F × Control.F × Control.F))
  exact Control.unequal.ne (card_of_primitive h Control.A).symm

open Lean in
run_cmd do
  for name in [``detect, ``transpose_le, ``primitive_of_chain, ``primitive_product,
      ``primitive_residues, ``card_transpose, ``card_transpose_quotient,
      ``card_conjugate_transpose, ``starResidues_reduce, ``starResidues_twice,
      ``Control.unequal, ``no_primitive] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Verified image sizes, conjugation at level N and the finite ring counterexample"

end Quadratic.Level.Adjoint
