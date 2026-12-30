import SweepBounds
import PairWitness

noncomputable section
namespace Inequality.Divisibility.Minors
open Adic Finset Matrix

variable {n : ℕ} {I : Type} [Finite I] (v : Adic.Place) (cap : ℝ) (x : I → Vec n)

/-- Start with the coordinate basis. Visit columns in order, choosing
    a maximum over the original augmented family each time. -/
def computed : Fin n → Fin n ⊕ I :=
  (List.finRange n).foldl (step v (augment x) (weight cap)) Sum.inl

theorem computed_pivot (pos : 0 < cap) :
    Pivot v (augment x) (weight cap) (computed v cap x) := by
  apply pivot_of_cover
  · intro a
    cases a <;> first | exact one_pos | exact pos
  · intro i
    simp
  · rw [select_identity, det_one, map_one]
    exact one_pos

def affordable (z : integers v) : Prop :=
  value v ((z : ℂ) * (select (augment x) (computed v cap x)).det) ≤
    ∏ j, weight cap (computed v cap x j)

theorem single_budget (z : integers v) (pos : 0 < cap) :
    affordable v cap x z ↔ CheckedPivot v z cap x := by
  constructor
  · exact fun h => ⟨_, computed_pivot v cap x pos, h⟩
  · exact fun h => (exchange_iff pos).mp h (computed v cap x)

theorem fits_iff (z : integers v) (pos : 0 < cap) :
    Fits v z cap x ↔ affordable v cap x z :=
  (criterion v pos).trans ((exchange_iff pos).symm.trans (single_budget v cap x z pos).symm)

end Inequality.Divisibility.Minors

namespace Inequality.Adic.Metrics.Tower.Auxiliary
open Divisibility Divisibility.Minors Module

variable {s t : ℕ} {u : Tower t} (a : u.Auxiliary) (v : Place)
    (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) [Finite W.G] (r : Rates) (full : ℕ) (raw : W.G → (Vec s →ₗ[ℂ] Vec t))

def pairBudget : Prop :=
  affordable v (threshold v r) (evaluations L W raw (a.pairRows v))
    ((prime v : integers v) ^ ⌊allowance v r full⌋₊)

theorem budget_iff :
    a.pairBudget v L W r full raw ↔ a.pairPivot v L W r full raw := by
  exact single_budget v _ _ _ (Real.rpow_pos_of_pos
    (by exact_mod_cast v.below.property.pos : 0 < (prime v : ℝ)) _)

end Inequality.Adic.Metrics.Tower.Auxiliary
end
