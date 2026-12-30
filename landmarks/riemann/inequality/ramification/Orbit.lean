import ReceiveOrbit
import Restriction

noncomputable section
namespace Inequality.Ramification
open Module LinearMap

variable {S : Type} [AddCommGroup S] [Module ℂ S]

/-- Label a basis by cyclic orbits of equal length. The column index
    within each slot labels the orbit, independently for each action. -/
structure Orbit (r : ℕ) (T : End ℂ S) where
  width : ℕ
  chart : S ≃ₗ[ℂ] (ZMod r → Vec width)
  shift : ∀ x i, chart (T x) i = chart x (i + 1)

namespace Orbit
variable {r : ℕ} {T : End ℂ S} (o : Orbit r T)

theorem power (n : ℕ) (x : S) (i : ZMod r) :
    o.chart ((T ^ n) x) i = o.chart x (i + n) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, End.mul_eq_comp, comp_apply, ih, o.shift, Nat.cast_succ, add_assoc]

include o in
theorem period : T ^ r = 1 := by
  ext x
  apply o.chart.injective
  funext i
  simp [o.power]

variable [NeZero r]

private theorem walk (P : ZMod r → Prop) (start : P 0) (step : ∀ i, P i → P (i + 1))
    (i : ZMod r) : P i := by
  have all (n : ℕ) : P (n : ZMod r) := by
    induction n with
    | zero => simpa using start
    | succ n ih => simpa using step n ih
  simpa using all i.val

def slot : ker (1 - T) →ₗ[ℂ] Vec o.width :=
  (LinearMap.proj 0).comp (o.chart.toLinearMap.comp (ker (1 - T)).subtype)

theorem injective : Function.Injective o.slot := by
  have fixed (x : ker (1 - T)) (i : ZMod r) : o.chart x.val (i + 1) = o.chart x.val i := by
    have h : x.val - T x.val = 0 := x.property
    rw [← o.shift, ← sub_eq_zero.mp h]
  intro x y h
  apply Subtype.ext
  apply o.chart.injective
  funext i
  exact Transported.orbit_unique (ZMod r) (Vec o.width) Eq (· + 1)
    (o.chart x.val) (o.chart y.val) (fun _ _ => Eq.symm) (fun _ _ _ => Eq.trans)
    (fixed x) (fixed y) 0 (walk (fun i => o.chart x.val i = o.chart y.val i)) h i

include o in
theorem fixedDimension [FiniteDimensional ℂ S] :
    r * finrank ℂ (ker (1 - T)) ≤ finrank ℂ S := by
  have dim : finrank ℂ S = r * o.width := by
    simpa [Vec, finrank_pi_fintype, ZMod.card] using o.chart.finrank_eq
  rw [dim]
  apply Nat.mul_le_mul_left
  simpa [Vec, finrank_pi] using LinearMap.finrank_le_finrank_of_injective o.injective

end Orbit
end Inequality.Ramification
end
