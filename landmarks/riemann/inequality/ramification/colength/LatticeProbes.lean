import BasisColength

noncomputable section
namespace Inequality.Divisibility.Colength
open Adic Matrix Module

variable {s t : ℕ} (v : Adic.Place)

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- Simultaneous bounds on evaluation maps define an integral module,
    even if the probe set is infinite. -/
def bounded {I : Type} (eval : I → Vec s →ₗ[ℂ] ℂ) (cap : ℝ) (pos : 0 ≤ cap) :
    Submodule (integers v) (Vec s) where
  carrier := {x | ∀ i, value v (eval i x) ≤ cap}
  zero_mem' := fun i => by simpa using pos
  add_mem' := by
    intro x y hx hy i
    rw [map_add]
    change ‖v.iso (_ + _)‖ ≤ cap
    rw [map_add]
    exact (PadicAlgCl.isNonarchimedean v.below _ _).trans (max_le (hx i) (hy i))
  smul_mem' := by
    intro c x hx i
    change value v (eval i ((c : ℂ) • x)) ≤ cap
    rw [map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left (nonneg v _) c.prop).trans (hx i)

variable (L : AddSubgroup (Vec s)) [Module.Finite ℤ L] [Module.Free ℤ L]
    (W : System s t) (f : Adic.Family t) (r : Rates) (full : ℕ)
    (raw : W.G → (Vec s →ₗ[ℂ] Vec t))

structure Certificate where
  tests : f.Twist → Set (Vec t →ₗ[ℂ] ℂ)
  detect : ∀ ξ, (prime v).Coprime (f.level ξ) →
    ∀ y, (∀ φ ∈ tests ξ, value v (φ y) ≤ 1) → y ∈ f.atTwist v ξ
  j : ℕ
  small : (j : ℝ) ≤ r.error (prime v) * full
  A : Matrix (Fin (finrank ℤ L)) (Fin (finrank ℤ L)) (integers v)
  cost : A.det ∣ (prime v : integers v) ^ j
  rows : ∀ i g ξ, (prime v).Coprime (f.level ξ) → ∀ φ ∈ tests ξ,
    value v (φ (raw g (∑ k, (A i k : ℂ) • columns L k))) ≤
      (prime v : ℝ) ^ (r.error (prime v) - r.gain (prime v))

def realize (mem : ∀ x ∈ W.integral, x ∈ L)
    (d : Certificate v L W f r full raw) :
    Chain (f.system W) (f.localData v) r full raw := by
  let I := W.G × (Σ ξ : {ξ // (prime v).Coprime (f.level ξ)}, ↥(d.tests ξ.val))
  let eval : I → Vec s →ₗ[ℂ] ℂ := fun i => i.2.2.val.comp (raw i.1)
  let cap := (prime v : ℝ) ^ (r.error (prime v) - r.gain (prime v))
  let N := bounded v eval cap (by unfold cap; positivity)
  have basis : Carries N ((prime v : integers v) ^ d.j) (columns L) := by
    refine ⟨d.A, d.cost, fun i p => ?_⟩
    exact d.rows i p.1 p.2.1.val p.2.1.property _ p.2.2.property
  exact {
    Probe := I
    gauge := fun i x => value v (eval i x)
    scale := fun i c x => by rw [map_smul, smul_eq_mul, map_mul]; rfl
    project := fun x h g ξ cop => d.detect ξ cop _ (fun φ hp => h (g, ⟨⟨ξ, cop⟩, ⟨φ, hp⟩⟩))
    j := d.j
    small := d.small
    source := N
    colength := fun n x hx => (for_basis v L N _).mp basis n x (fun i => mem _ (hx i))
    bound := fun _ h => h }

end Inequality.Divisibility.Colength
end
