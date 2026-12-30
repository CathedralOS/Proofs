import ReceiveEvents
import Mathlib.Analysis.Calculus.MeanValue

namespace Poincare.Width
open Set

/-- Carry a comparison through the observations and the final interval.
    The event at the right endpoint belongs to the slab estimate. -/
theorem propagate {n : ℕ} {H : ℝ} (time : Fin (n + 1) → ℝ)
    (zero : time 0 = 0) (increasing : StrictMono time) (bounded : ∀ i, time i ≤ H)
    (P : ℝ → Prop) (start : P 0)
    (step : ∀ a b, 0 ≤ a → a < b → b ≤ H →
      (∀ t ∈ Ioo a b, t ∉ Set.range (fun i : Fin n => time i.succ)) → P a → P b) :
    P H := by
  have lower (i : Fin (n + 1)) : 0 ≤ time i := zero ▸ increasing.monotone (Fin.zero_le i)
  refine Transported.event_bound (Fin n) ℝ (fun i => time i.castSucc) (fun i => time i.succ)
    0 (time (Fin.last n)) H (· ≤ ·) (· < ·) False P
    (fun _ _ h => not_le.mpr h) ?_ (fun i => lower i.castSucc)
    (fun i => increasing.monotone (Fin.castSucc_le_succ i)) (fun i => bounded i.succ)
    (fun j => increasing.monotone (Fin.le_last _)) (lower _) (bounded _) le_rfl ?_ start ?_
  · intro i j Q left right
    rcases lt_or_ge j i with earlier | later
    · exact left (increasing.monotone (show j.succ ≤ i.castSucc from earlier))
    · exact right (increasing.monotone (Fin.succ_le_succ_iff.mpr later))
  · intro predicate base advance
    refine Fin.induction (motive := fun i => predicate (time i)) ?_ advance (Fin.last n)
    rwa [zero]
  · intro a b ha hab hb clear prior
    rcases hab.eq_or_lt with rfl | ordered
    · exact prior
    apply step a b ha ordered hb _ prior
    rintro _ inside ⟨j, rfl⟩
    exact clear j inside.1 inside.2

/-- Requiring the closed right endpoint to be event free would allow
    an upward jump at the horizon. One event at 1 already suffices. -/
example : ∃ P : ℝ → Prop, P 0 ∧ ¬P 1 ∧
    ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 1 ∉ Ioc a b → P a → P b := by
  refine ⟨(· < 1), zero_lt_one, lt_irrefl _, ?_⟩
  intro a b _ _ hb clear prior
  exact hb.lt_of_ne fun eq => clear ⟨prior, eq.ge⟩

/-- info: 'Poincare.Width.propagate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms propagate

end Poincare.Width
