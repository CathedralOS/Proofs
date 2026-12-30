namespace GapTrial
open Lean Matrix NumberField Inequality.Ramification.Trace
open scoped Matrix

variable {E : Type} [Field E] {d : ℕ}

-- Quantify over every embedding and require a strict bound at each one.
theorem required [NumberField E] (M : Matrix (Fin d) (Fin d) E)
    (unitary : ∀ σ : E →+* ℂ, M.map σ ∈ unitaryGroup (Fin d) ℂ)
    (π : E) (large : ∀ σ : E →+* ℂ, 2 * (d : ℝ) < ‖σ π‖)
    (multiple : ∃ q : 𝓞 E, M.trace - d = π * (q : E)) : M = 1 :=
  identity_of_multiple M unitary π large multiple

run_meta do
  let proof ← getConstInfo ``identity_of_multiple
  unless proof.type == (← getConstInfo ``required).type do throwError "changed trace theorem"
  let some body := proof.value? (allowOpaque := true) | throwError "missing trace proof"
  for name in [``Transported.small_multiple, ``NumberField.exists_conjugate_one_le_norm,
               ``Inequality.Ramification.Trace.bound, ``rigid] do
    unless body.getUsedConstantsAsSet.contains name do throwError "missing trace step {name}"
  for name in [``required, ``boundary, ``shear] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axioms in {name}"
    IO.println s!"verified {name} with {axioms}"

end GapTrial
