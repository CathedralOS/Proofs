import Exchange

noncomputable section
namespace Inequality.Adic.Hecke
open New Real Ratios Finset
open scoped ComplexOrder

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  {s t : ℕ} {f : Family t} {a : Pairing f} {base : f.Twist}
  {det : f.Twist → ℂ} {direction : ℝ}

-- The comparison operator and the three exchanges share exactly the
-- same ratio and choice of twist at every place.
structure Operators (D : @Data P fields) (a : Pairing f) (base : f.Twist)
    (det : f.Twist → ℂ) (direction : ℝ) where
  atTwist : f.Twist → Comparison.Lift t
  gram : ∀ ξ, det ξ = (atTwist ξ).gram.det
  ρ : f.Twist → ℂ
  regular : ∀ ξ, ρ ξ ≠ 0
  faithful : Function.Injective (atTwist base).pairing
  paired : ∀ ξ z, (atTwist ξ).pairing z = ρ ξ • (atTwist base).pairing z
  energy : ∀ σ, (atTwist base).Energy σ (growth D)
  β : ℕ → ℝ
  total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, β p ≤ allowance D
  clearing : ∀ v, (atTwist (a.choose v)).Clearing v (D.r * β (prime v))
  exchanges : Exchanges D a ρ direction

def Operators.comparison (d : Operators D a base det direction) (hl : 45 ≤ D.logB) :
    Comparison.Operators a base det (growth D) D.r (allowance D)
      (10 * D.m * D.x₁ + remaining D * (6 * allowance D - direction)) where
  atTwist := d.atTwist
  gram := d.gram
  ρ := d.ρ
  regular := d.regular
  faithful := d.faithful
  paired := d.paired
  energy := d.energy
  β := d.β
  total := d.total
  clearing := d.clearing
  inverse := by
    apply increase (d.exchanges.five hl)
    have hx : 0 < D.x₁ := exp_pos _
    have hB : 0 ≤ allowance D := by linarith [twelve D hl]
    linarith only [mul_nonneg (show 0 ≤ (remaining D : ℝ) by positivity) hB,
      mul_nonneg (show 0 ≤ (D.m : ℝ) by positivity) hx.le]

structure SystemData (D : @Data P fields) (W : System s t) (f : Family t)
    extends Pairing f where
  positive : W.matrix.PosDef
  injective : Function.Injective W.lift
  fixed : ∀ (σ : ℂ ≃+* ℂ) i j, σ (W.matrix i j) = W.matrix i j
  short : ∀ v ∈ auxiliary, ∀ σ, W.size v σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)
  turn : Chain toPairing (turns D.m) (5 * D.r) D.x₁
  factor : ∀ ξ, (‖γ ξ‖ : ℂ) = turn.scalar ξ
  base : f.Twist
  det : ℕ → f.Twist → ℂ
  chain : Chain toPairing (quotients D.m) (5 * D.r) D.x₁
  volume : ∀ ξ, (Covolume.metric W).det / (form ξ).det =
    (chain.scalar ξ)⁻¹ ^ t * ∏ j ∈ Icc 1 D.m, det j base / det j ξ
  direction : ℝ
  main : W.main = D.m * remaining D * direction
  operators : ∀ j ∈ Icc 1 D.m, Operators D toPairing base (det j) direction

def SystemData.comparison {W : System s t} (d : SystemData D W f) (hl : 45 ≤ D.logB) :
    Comparison.SystemData D W f where
  toPairing := d.toPairing
  positive := d.positive
  injective := d.injective
  fixed := d.fixed
  short := d.short
  turn := d.turn
  factor := d.factor
  base := d.base
  det := d.det
  chain := d.chain
  volume := d.volume
  direction := d.direction
  main := d.main
  operators j hj := (d.operators j hj).comparison hl

end Inequality.Adic.Hecke
end
