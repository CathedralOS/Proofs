import FromPoints
import OrbitChecks

noncomputable section
namespace Inequality.Ramification.Checks
open Module LinearMap

-- Moving one step changes the value by a sign. The original coordinates
-- cannot serve directly as shift coordinates.
abbrev Pair := ZMod 2 → Vec 1

def signed : End ℂ Pair where
  toFun v i := -v (i + 1)
  map_add' v w := by ext; simp [add_comm]
  map_smul' a v := by ext; simp

def twist : Evaluations 2 (ZMod 2) signed where
  size := 1
  values := LinearEquiv.refl ℂ _
  free x := fun _ _ h => add_right_cancel h
  period := by
    rw [pow_two, End.mul_eq_comp]
    apply LinearMap.ext
    intro v
    funext i j
    have back : i + 1 + 1 = i := by rw [add_assoc, show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
    simp [signed, back]
  reflect v x h := by
    change -v (x + 1) = 0 at h
    change v (1 + x) = 0
    rw [add_comm]
    exact neg_eq_zero.mp h

example : 2 * finrank ℂ (ker (1 - signed)) ≤ finrank ℂ Pair :=
  twist.chart.fixedDimension

-- The identity on the same pair has square one, yet cannot reflect
-- vanishing along the point shift.
example : ¬ ∀ (v : Pair) (x : ZMod 2), (1 : End ℂ Pair) v x = 0 → v (x + 1) = 0 := by
  intro h
  have bad := h (fun i _ => if i = 0 then 0 else 1) 0 (by ext; simp)
  simpa using congrFun bad 0

run_cmd do
  checkRoute ``Criterion.fromPoints ``Criterion.fromAdaptive
    ``Projection.PointEstimates ``Projection.pointCost
    [``Scalars.restrict, ``Scalars.evaluation, ``Evaluations.chart, ``Evaluations.bijective,
      ``Evaluations.reflectPower, ``enumerate, ``Projection.adaptive]

end Inequality.Ramification.Checks
end
