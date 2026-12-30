import FromOrbits
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Checks
open Lean Module LinearMap Short

-- A nontrivial cyclic action with one free orbit.
abbrev Slots := ZMod 3 → Vec 1

def shift : End ℂ Slots where
  toFun x i := x (i + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

example : 3 * finrank ℂ (ker (1 - shift)) ≤ finrank ℂ Slots :=
  Orbit.fixedDimension (T := shift) (r := 3) ⟨1, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩

-- The identity is also periodic. It admits no such chart, even on the
-- same three coordinates. Its difference annihilates every vector.
example : (1 : End ℂ Slots) ^ 3 = 1 ∧ IsEmpty (Orbit 3 (1 : End ℂ Slots)) := by
  refine ⟨one_pow _, ⟨fun o => ?_⟩⟩
  have h := o.fixedDimension
  rw [sub_self, ker_zero, finrank_top] at h
  norm_num [Slots, Vec, finrank_pi_fintype, ZMod.card] at h

-- A nonzero constant vector is excluded by the zero-sum equation.
example : (fun _ _ => 1) ∉ range (differences [shift]) := by
  rw [image (r := 3) _ (by simp) (by
    simp only [List.mem_singleton, forall_eq]
    exact Orbit.period (r := 3) (T := shift)
      ⟨1, LinearEquiv.refl ℂ _, fun _ _ => rfl⟩)]
  intro h
  have bad := congrFun (congrFun (h shift (by simp)) 0) 0
  norm_num [cycleSum, Finset.sum_range_succ, shift, pow_two, End.mul_eq_comp] at bad

def checkRoute (goal prior premise cost : Name) (steps : List Name := []) :
    Lean.Elab.Command.CommandElabM Unit := do
  let old ← getConstInfo prior
  let target ← getConstInfo goal
  let expected := old.type.replace fun e =>
    if e.isConstOf ``Projection.HeckeEstimates then some (mkConst premise)
    else none
  unless expected != old.type && target.type == expected && target.levelParams.isEmpty do
    throwError "Changed the conditional endpoint"
  for name in [goal, cost, ``Cut.codim, ``Cut.range_eq] do
    let used ← collectAxioms name
    unless used.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {used}"
  let env ← getEnv
  let mut pending := #[goal]
  let mut seen : NameSet := {}
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    let root := env.header.moduleNames[i.toNat]!.getRoot
    if [`Mathlib, `Init, `Lean, `Std].contains root then continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    pending := pending ++ body.getUsedConstants
  for name in steps ++ [prior, ``Cut.codim, ``fraction, ``Orbit.fixedDimension, ``Cut.range_eq,
      ``image, ``integrate, ``Transported.orbit_unique, ``Transported.joint_preimage] do
    unless seen.contains name do throwError "No proof path to {name}"
  let saved := (seen.toArray.filter (·.getPrefix == `Transported)).map Name.toString
  let routes ← IO.ofExcept (← IO.ofExcept <| Json.parse (include_str "chain.json")).getArr?
  let some weighted := routes.find? (fun obj => obj.getObjValD "root" == Json.str "Criterion.fromWeighted")
    | throwError "Missing reference inventory"
  let prior ← IO.ofExcept <| weighted.getObjValAs? (Array String) "saved_omega"
  let extra := #[``Transported.recover_norm, ``Transported.next_slot, ``Transported.orbit_unique,
    ``Transported.joint_preimage]
  for name in extra do
    unless (← collectAxioms name).isEmpty do throwError "Unexpected axiom in {name}"
  unless saved.qsortOrd == (prior ++ extra.map Name.toString).qsortOrd do
    throwError "Unexpected Omega dependency set {saved}"
  logInfo m!"Verified {saved.size} saved Omega definitions in {goal}"

run_cmd do
  checkRoute ``Criterion.fromOrbits ``Criterion.fromHecke
    ``Projection.OrbitEstimates ``Projection.orbitCost

end Inequality.Ramification.Checks
