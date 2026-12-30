import Endpoint
import Lean.Util.CollectAxioms

namespace FinitePlaceChecks
open Lean Inequality Inequality.Adic

-- The prime itself demonstrates that reversing the valuation inequality
-- on divisibility would be unsound.
theorem nonunit (v : Place) : ¬ (prime v : integers v) ∣ 1 := by
  rw [divides_iff]
  have h : (1 : ℝ) < prime v := by exact_mod_cast v.below.prop.one_lt
  have cast : ((prime v : integers v) : ℂ) = (prime v : ℂ) := by norm_cast
  rw [Subring.coe_one, map_one, cast, here]
  exact not_le.mpr (inv_lt_one_of_one_lt₀ h)

-- Test both numerical conclusions for one and the same family of places.
variable {s t : ℕ} {W : System s t} {f : Family t} {unit b x loss : ℝ}

example (d : Source W f unit) (g : W.G) {I : Type} [Fintype I] (y : I → Vec t)
    (h : ∀ i, y i ∈ W.maps g '' W.integral) :
    (f.system W).places.Index y (s * (2 * unit)) :=
  Divisibility.single d.data g y h

example (d : Source W f unit) (a : Estimates W f b x loss) (hb : 0 < b)
    (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b) (charges : 2 * b ≤ loss)
    {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ} (hi : LinearIndependent ℂ y)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (index : (f.system W).places.Index y δ)
    (small : W.Covolume y c) : t * (W.main - 2 * loss) ≤ c + 2 * δ :=
  Covolume.long (a.bounds d) hb room charges hi many index small

run_cmd do
  let prior ← getConstInfo ``Criterion.fromCovolume
  let target ← getConstInfo ``Criterion.fromAdicPlaces
  let expected := prior.type.replace fun expr =>
    if expr.isConstOf ``Projection.CovolumeEstimates then
      some (mkConst ``Projection.AdicEstimates)
    else none
  unless expected != prior.type && target.type == expected && target.levelParams.isEmpty do
    throwError "Changed the field choice, premise or endpoint"
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``above, ``power_divides, ``nonunit, ``Criterion.fromAdicPlaces] do
    let used ← collectAxioms name
    unless used.all permitted.contains do
      throwError "Unexpected axioms for {name} in {used}"
    logInfo m!"{name} uses {used}"

end FinitePlaceChecks
