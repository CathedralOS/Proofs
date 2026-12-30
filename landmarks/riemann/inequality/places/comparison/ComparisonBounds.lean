import ComparisonMaps

noncomputable section
namespace Inequality.Adic.Comparison
open Module Real Finset New Ratios
open scoped ComplexOrder

variable {s t : ℕ} {f : Family t} {P : Parameters} {fields : Construction.Fields}
  {a : Pairing f} {base : f.Twist} {det : f.Twist → ℂ} {arch rank budget hecke : ℝ}

-- Each twist may have its own ambient dimension. The pairing identity
-- compares operators on the common source, before taking determinants.
structure Operators (a : Pairing f) (base : f.Twist) (det : f.Twist → ℂ)
    (arch rank budget hecke : ℝ) where
  atTwist : f.Twist → Lift t
  gram : ∀ ξ, det ξ = (atTwist ξ).gram.det
  ρ : f.Twist → ℂ
  regular : ∀ ξ, ρ ξ ≠ 0
  faithful : Function.Injective (atTwist base).pairing
  paired : ∀ ξ z, (atTwist ξ).pairing z = ρ ξ • (atTwist base).pairing z
  energy : ∀ σ, (atTwist base).Energy σ arch
  β : ℕ → ℝ
  total : ∀ S : Finset ℕ, (∀ p ∈ S, Nat.Prime p) → ∑ p ∈ S, β p ≤ budget
  clearing : ∀ v, (atTwist (a.choose v)).Clearing v (rank * β (prime v))
  inverse : valuations.Height (fun v => (ρ (a.choose v))⁻¹) hecke

def Operators.compression (d : Operators a base det arch rank budget hecke) :
    Compression a base det arch rank budget hecke where
  δ ξ := (d.atTwist ξ).compress.det
  ρ := d.ρ
  β := d.β
  nonzero := by
    rw [d.gram, Lift.determinant]
    exact fun eq => LinearMap.det_eq_zero_iff_ker_ne_bot.mp eq
      (LinearMap.ker_eq_bot.mpr d.faithful)
  regular := d.regular
  twist ξ := by
    have eq : (d.atTwist ξ).pairing = d.ρ ξ • (d.atTwist base).pairing :=
      LinearMap.ext (d.paired ξ)
    rw [d.gram, d.gram, Lift.determinant, Lift.determinant, eq, LinearMap.det_smul,
      mul_comm]
    simp [Vec]
  infinite σ := (d.atTwist base).infinite (d.energy σ)
  finite v := (d.atTwist (a.choose v)).finite (d.clearing v)
  total := d.total
  inverse := d.inverse

-- Supply the same height slot as Short.Inputs, keeping its data, dimension,
-- choice of twists, matrix and main term.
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
  operators : ∀ j ∈ Icc 1 D.m, Operators toPairing base (det j) (growth D)
    D.r (allowance D) (10 * D.m * D.x₁ + remaining D * (6 * allowance D - direction))

def SystemData.bounds {D : @Data P fields} {W : System s t}
    (d : SystemData D W f) (hl : 45 ≤ D.logB) :
    Ratios.Bounds W f D.m (5 * D.r) D.b D.x₁ (D.f * D.a * D.logB ^ 4) where
  toPairing := d.toPairing
  positive := d.positive
  injective := d.injective
  fixed := d.fixed
  short := d.short
  turn := d.turn
  factor := d.factor
  lifts := Lifts.ofCompression D hl d.base d.det d.chain d.volume d.direction d.main
    (fun j hj => (d.operators j hj).compression)

end Inequality.Adic.Comparison
end
