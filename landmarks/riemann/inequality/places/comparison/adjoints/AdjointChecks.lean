import WeightedActions

namespace Inequality.Adic.Comparison
open Module Lean

/-- An oblique projection is idempotent but its kernel is not perpendicular
    to its range. The adjoint condition cannot just be left out. -/
theorem oblique :
    ∃ e : End ℂ (Vec 2), (∀ x, e (e x) = e x) ∧
      ¬ HasDual (⟨2, LinearMap.id, Function.injective_id⟩ : Coordinates 2) 1 e e := by
  let e : End ℂ (Vec 2) := {
    toFun := fun x _ => x 0
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  refine ⟨e, fun _ => rfl, fun h => ?_⟩
  have eq := h.perpendicular ![1, 0] ![0, 1] rfl
  simp [Coordinates.arch, PiLp.inner_apply, Fin.sum_univ_two, e] at eq

run_cmd do
  let env ← getEnv
  for (src, dst) in [
      (``Split.ofGenerators, ``Split.ofTests), (``Split.ofGenerators, ``Generated.dual),
      (``Split.ofGenerators, ``HasDual.projector), (``Generated.dual, ``HasDual.generated),
      (``HasDual.projector, ``HasDual.perpendicular),
      (``HasDual.perpendicular, ``Transported.normal_range),
      (``Generated.ofActions, ``Action.dual), (``Action.dual, ``Action.preserve)] do
    let mut pending := #[src]
    let mut seen : NameSet := {}
    while let some current := pending.back? do
      pending := pending.pop
      if seen.contains current then continue
      seen := seen.insert current
      if current == dst then break
      if env.getModuleIdxFor? current != env.getModuleIdxFor? src then continue
      let some body := (← getConstInfo current).value? (allowOpaque := true) | continue
      pending := pending ++ body.getUsedConstants
    unless seen.contains dst do throwError "{src} lost {dst}"
  unless (← collectAxioms ``Transported.normal_range).isEmpty do
    throwError "Unexpected axiom in the saved normality proof"
  for n in [``Split.ofGenerators, ``Generated.ofActions, ``oblique] do
    let axioms ← collectAxioms n
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms in {n}: {axioms}"
  logInfo "Checked generated adjoints, normality and the oblique projection counterexample"

end Inequality.Adic.Comparison
