import RallisProduct

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

open New Real Ratios

def Rows.energy (r : Rows k) (x : Vec k) : ℝ :=
  ∑ i, ‖(r.coeff.map (Int.cast : ℤ → ℂ) *ᵥ x) i‖ ^ 2

theorem Rows.energy_eq (r : Rows k) (x : Vec k) :
    (Star.star x ⬝ᵥ r.gram ℂ *ᵥ x).re = r.energy x := by
  let C := r.coeff.map (Int.cast : ℤ → ℂ)
  have gram : r.gram ℂ = Cᴴ * C := by
    ext
    simp [C, Rows.gram, Matrix.mul_apply]
  rw [gram, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, dotProduct, Complex.re_sum]
  simp only [Rows.energy, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rfl

namespace Tower
variable {P : Parameters} {fields : Construction.Fields}
    {D : @Data P fields} {u : Tower t} {a : Auxiliary u}

def energy (u : Tower t) (x : Vec t) (σ : ℂ ≃+* ℂ) :=
  (u.eval u.base).rows.energy (σ ∘ ((u.eval u.base).lift *ᵥ x))

theorem size (W : System s t) (x : Vec t) (σ : ℂ ≃+* ℂ) :
    (u.system W).size x σ = u.energy x σ :=
  (u.eval u.base).rows.energy_eq _

/-- The analytic inputs concern the same lifts as the comparison estimates.
    At each valid stage the determinant function is supplied by its operators. -/
structure Inputs (D : @Data P fields) (W : System s t) (u : Tower t) (a : Auxiliary u) where
  small : ∀ x ∈ a.vectors, ∀ σ, u.energy x σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)
  turn : Chain (u.pairing a) (turns D.m) (5 * D.r) D.x₁
  factor : ∀ ξ, (‖a.γ ξ‖ : ℂ) = turn.scalar ξ
  chain : Chain (u.pairing a) (quotients D.m) (5 * D.r) D.x₁
  direction : ℝ
  main : W.main = D.m * remaining D * direction
  stages : ∀ j ∈ Icc 1 D.m, Σ det, Hecke.Operators D (u.pairing a) u.base det direction

namespace Inputs
variable {W : System s t} (d : Inputs D W u a)

/-- Operators outside the chain do not occur in the products. -/
def single (j : ℕ) (ξ : u.Twist) : Operator t :=
  if hj : j ∈ Icc 1 D.m then ((d.stages j hj).2.atTwist ξ).gram else 0

def realize (h : Rallis u D.m d.single d.chain.scalar) :
    Hecke.SystemData D (u.system W) u.family where
  toPairing := u.pairing a
  positive := (u.eval u.base).rows.positive
  injective := (u.eval u.base).separate
  fixed := (u.eval u.base).rows.fixed
  short x hx σ := (size (u := u) W x σ).trans_le (d.small x hx σ)
  turn := d.turn
  factor := d.factor
  base := u.base
  det j ξ := (d.single j ξ).det
  chain := d.chain
  volume ξ := by
    rw [u.metric]
    exact h.volume ξ
  direction := d.direction
  main := d.main
  operators j hj := by
    have eq : (fun ξ : u.Twist => (d.single j ξ).det) = (d.stages j hj).1 := by
      funext ξ
      rw [single, dite_eq_left hj]
      exact ((d.stages j hj).2.gram ξ).symm
    exact Eq.mp (congrArg (fun det : u.Twist → ℂ => Hecke.Operators D (u.pairing a) u.base det d.direction)
      eq.symm) (d.stages j hj).2

end Inputs
end Tower

end Inequality.Adic.Metrics
end
