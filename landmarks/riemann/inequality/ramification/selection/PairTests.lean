import SelectedPlaces
import GaugeProbes
import BoundCertificate

noncomputable section
namespace Inequality.Adic.Metrics.Tower.Auxiliary
open Divisibility Divisibility.Minors Module Finset

variable {s t : ℕ} {u : Tower t} (a : u.Auxiliary) (v : Place)

abbrev pairedFamily := u.family.selected a.choose

open scoped Classical in
/-- The coordinates selected at v and at its conjugate are both
    evaluated at v. The two selected twists may have different sizes. -/
def pairRows : Finset (Vec t →ₗ[ℂ] ℂ) :=
  univ.image (u.probe v (a.choose v)) ∪ univ.image (u.probe v (a.choose (conjugate v)))

theorem count : (a.pairRows v).card ≤ u.k (a.choose v) + u.k (a.choose (conjugate v)) := by
  classical
  unfold pairRows
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
    exact card_image_le.trans (by simp)

theorem membership (y : Vec t) :
    (∀ φ ∈ a.pairRows v, value v (φ y) ≤ 1) ↔
    y ∈ a.pairedFamily.atTwist v () := by
  classical
  change _ ↔ y ∈ u.family.atTwist v (a.choose v) ∧
    y ∈ u.family.atTwist v (a.choose (conjugate v))
  rw [← u.probe_iff, ← u.probe_iff]
  simp only [pairRows, forall_mem_union, forall_mem_image, mem_univ, forall_const]

variable (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (r : Rates) (full : ℕ) (raw : W.G → Vec s →ₗ[ℂ] Vec t)

def pairBound : Prop :=
  Bound v ((prime v : integers v) ^ ⌊allowance v r full⌋₊) (threshold v r)
    (evaluations L W raw (a.pairRows v))

/-- No assumption about the spectrum of sizes of joint determinants. -/
def pairTests (h : a.pairBound v L W r full raw) :
    LocalTests v L W a.pairedFamily r full raw where
  tests := a.pairRows v
  detect _ _ y := (a.membership v y).mp
  minors := h

end Inequality.Adic.Metrics.Tower.Auxiliary
end
