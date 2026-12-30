import Covolume

open Lean

namespace CovolumeChallenge
open New Inequality

private def expected [Construction.Fields] : Prop :=
  ∀ {P : Parameters} (D : Data P), 45 ≤ D.logB →
    ∃ (s t : ℕ) (W : System s t),
      Inequality.Covolume.Inputs W D.b D.x₁ (D.m * D.totalRemainder)
        (D.f * D.a * D.logB ^ 4) (D.f * D.a * D.logB ^ 3)

run_cmd Lean.Elab.Command.liftTermElabM do
  let previous ← getConstInfo ``Criterion.fromDivisibility
  let target ← getConstInfo ``Criterion.fromCovolume
  let statement := previous.type.replace fun term =>
    if term.isConstOf ``Projection.DivisibilityEstimates then
      some (mkConst ``Projection.CovolumeEstimates)
    else none
  unless statement != previous.type && target.levelParams.isEmpty && target.type == statement do
    throwError "Changed cutoff, premise or endpoint in the covolume reduction"
  unless ← Meta.isDefEq (mkConst ``expected) (mkConst ``Projection.CovolumeEstimates) do
    throwError "Changed scales or field parameters"

-- Keep the improved coefficient in the checked statement, even though
-- the existing caller only asks for the bound with coefficient three.
example {s t : ℕ} {W : System s t} {b x loss unit : ℝ} {d : Divisibility.Data W unit}
    (a : Covolume.Bounds d b x loss) (hb : 0 < b)
    (room : 4 * (2 * x ^ 2 + b⁻¹) ≤ b) (charges : 2 * b ≤ loss)
    {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ} (hi : LinearIndependent ℂ y)
    (many : (1 - 4 / b ^ 2) * t ≤ n) (index : W.places.Index y δ) (small : W.Covolume y c) :
    t * (W.main - 2 * loss) ≤ c + 2 * δ :=
  Covolume.long a hb room charges hi many index small

end CovolumeChallenge
