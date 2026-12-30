import PointChecks
import FromResidues

namespace Inequality.Ramification.Checks
open Residues

-- In F₅, −1 has fourth power one but misses the nonzero residue 2.
-- A cycle built from an arbitrary unit need not enumerate the units.
example : (-1 : ZMod 5) ^ 4 = 1 ∧ (2 : ZMod 5) ≠ 0 ∧
    ∀ j : Fin 4, (-1 : ZMod 5) ^ j.val ≠ 2 := by decide

example : ∀ x : ZMod 5, x ≠ 0 → ∃ j : Fin 4, (2 : ZMod 5) ^ j.val = x := by decide

run_cmd do
  checkRoute ``Criterion.fromResidues ``Criterion.fromAdaptive
    ``Projection.ResidueEstimates ``Projection.residueCost
    [``Criterion.fromPoints, ``Equations.cycles, ``sum_eq, ``powersEquiv, ``orders, ``primitive, ``Scalars.restrict,
      ``Evaluations.chart, ``Projection.adaptive]

end Inequality.Ramification.Checks
