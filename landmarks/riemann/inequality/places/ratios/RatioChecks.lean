import FromRatios
import Lean.Util.CollectAxioms

namespace RatioChecks
open Lean Inequality Inequality.Adic Inequality.Adic.Ratios

-- The level power at the excluded prime need not be a unit.
theorem excluded (v : Place) : value v (levelPower (prime v) 1) ≠ 1 := by
  intro h
  have eq := congrArg (fun x : ℝ => x ^ 2) h
  change value v _ ^ 2 = 1 ^ 2 at eq
  rw [← map_pow, levelSquare, zpow_one, here, one_pow] at eq
  have hp : (1 : ℝ) < prime v := by exact_mod_cast v.below.prop.one_lt
  exact (inv_lt_one_of_one_lt₀ hp).ne eq

-- The strict triangle cannot be replaced by the weak one.
example : (quotients 3).card = 3 ∧ (turns 3).card = 9 := by decide

example {s t m width : ℕ} {W : System s t} {f : Family t} {b x loss : ℝ}
    (d : Bounds W f m width b x loss) (hm : 0 < (m : ℝ)) (hx : 0 ≤ x)
    (room : 2 * ((m : ℝ) * m * (width * x)) ≤ b) :
    valuations.Height (fun v => (Star.star (d.γ (d.choose v)) * d.γ (d.choose v))⁻¹) b ∧
    valuations.Height (fun v => (Covolume.metric W).det / (d.form (d.choose v)).det)
      (t * (b / 4 + loss - W.main)) :=
  ⟨turnCharge d.turn hx room d.factor, d.lifts.volume hm.ne' hx room⟩

run_cmd do
  let prior ← getConstInfo ``Criterion.fromAdicPlaces
  let target ← getConstInfo ``Criterion.fromRatios
  let expected := prior.type.replace fun expr =>
    if expr.isConstOf ``Projection.AdicEstimates then
      some (mkConst ``Projection.RatioEstimates)
    else none
  unless expected != prior.type && target.type == expected && target.levelParams.isEmpty do
    throwError "Changed the field choice, premise or endpoint"
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``excluded, ``levelUnit, ``turnCharge, ``Lifts.volume, ``Criterion.fromRatios] do
    let used ← collectAxioms name
    unless used.all permitted.contains do
      throwError "Unexpected axioms for {name} in {used}"
    logInfo m!"{name} uses {used}"

end RatioChecks
