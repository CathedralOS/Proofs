import LocalPairing

noncomputable section
namespace Inequality.Adic.Metrics
open Matrix Finset
open scoped Matrix ComplexOrder

variable {s t k : ℕ}

structure Tower (t : ℕ) where
  Twist : Type
  base : Twist
  level : Twist → ℕ
  k : Twist → ℕ
  eval : ∀ ξ, Evaluation (k ξ) t
  gauge : ∀ ξ, Gauge (eval ξ).rows

namespace Tower
variable (u : Tower t)

def family : Family t where
  Twist := u.Twist
  level := u.level
  atTwist v ξ := {x | (u.gauge ξ).integral v ((u.eval ξ).lift *ᵥ x)}

def system (W : System s t) : System s t :=
  { W with
    k := u.k u.base
    lift := (u.eval u.base).lift.toLin'
    matrix := (u.eval u.base).rows.gram ℂ
    positive := (u.eval u.base).rows.positive.posSemidef }

theorem metric (W : System s t) : Covolume.metric (u.system W) = (u.eval u.base).form := by
  change (LinearMap.toMatrix' (u.eval u.base).lift.toLin')ᴴ * (u.eval u.base).rows.gram ℂ *
    LinearMap.toMatrix' (u.eval u.base).lift.toLin' = _
  rw [LinearMap.toMatrix'_toLin']
  rfl

/-- The choice of allowed twists and spanning vectors still carries the
    arithmetic input. The test on each vector is just coordinatewise. -/
structure Auxiliary (u : Tower t) where
  choose : Place → u.Twist
  allowed : ∀ v, (prime v).Coprime (u.level (choose v))
  γ : u.Twist → ℂ
  nonzero : ∀ ξ, γ ξ ≠ 0
  vectors : Set (Vec t)
  span : Submodule.span ℂ vectors = ⊤
  scaled : ∀ v ξ, (prime v).Coprime (u.level ξ) → ∀ z ∈ vectors,
    (u.gauge ξ).integral v ((u.eval ξ).lift *ᵥ (γ ξ • z))

def pairing (a : Auxiliary u) : Pairing u.family where
  choose := a.choose
  allowed := a.allowed
  form ξ := (u.eval ξ).form
  nonsingular ξ := (u.eval ξ).positive.det_pos.ne'
  integral v ξ _ x hx y hy := by
    rw [(u.eval ξ).pairing]
    exact (u.gauge ξ).bound v hx hy
  γ := a.γ
  nonzero := a.nonzero
  auxiliary := a.vectors
  span := a.span
  scaled := a.scaled

end Tower

end Inequality.Adic.Metrics
end
