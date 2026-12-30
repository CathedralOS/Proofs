import Covolume
import Adic

noncomputable section
namespace Inequality.Adic
open Real Matrix

def valuations : Covolume.Valuations Place prime where
  value := value
  nonneg := nonneg
  here := here
  away := away
  above := above
  stable := stable

theorem power_divides (v : Place) (x : integers v) (j : ℕ) :
    x ∣ (prime v : integers v) ^ j ↔ (prime v : ℝ) ^ (-(j : ℝ)) ≤ value v x := by
  rw [divides_iff]
  have cast : (((prime v : integers v) ^ j : integers v) : ℂ) = (prime v : ℂ) ^ j := by norm_cast
  rw [cast, map_pow, here, inv_pow, Real.rpow_neg (by positivity), rpow_natCast]

-- Integers at v are the vectors integral for every allowed twist.
-- A twist is allowed if its level is prime to the prime below v.
structure Family (t : ℕ) where
  Twist : Type
  level : Twist → ℕ
  atTwist : Place → Twist → Set (Vec t)

variable {s t : ℕ} {unit b x loss : ℝ}

namespace Family
variable (f : Family t)

def integral (v : Place) : Set (Vec t) :=
  {y | ∀ ξ, (prime v).Coprime (f.level ξ) → y ∈ f.atTwist v ξ}

def localData (v : Place) : Divisibility.Place t (prime v) where
  prime := v.below.prop
  O := integers v
  value := value v
  nonneg := nonneg v
  integers y := y.prop
  here := here v
  away := away v
  integral := f.integral v

-- All spaces, maps and norms are unchanged. Use the actual local rings
-- in the determinant witnesses instead of an unspecified set of places.
def system (W : System s t) : System s t :=
  { W with places := Divisibility.places prime f.localData }

end Family

structure Source (W : System s t) (f : Family t) (unit : ℝ) where
  rates : Divisibility.Rates
  budget : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) → ∑ l ∈ U, rates.error l * log l ≤ unit
  full : ℕ
  omitted : ℝ
  half : omitted ≤ 2⁻¹
  dimension : (1 - omitted) * full ≤ (s : ℝ)
  raw : W.G → (Vec s →ₗ[ℂ] Vec t)
  normalized : ∀ g, W.maps g = rates.scalar • raw g
  chain : ∀ v, Divisibility.Chain (f.system W) (f.localData v) rates full raw

variable {W : System s t} {f : Family t}

def Source.data (d : Source W f unit) : Divisibility.Data (f.system W) unit :=
  { d with
    place := f.localData
    model := rfl }

structure Pairing (f : Family t) where
  choose : Place → f.Twist
  allowed : ∀ v, (prime v).Coprime (f.level (choose v))
  form : f.Twist → Matrix (Fin t) (Fin t) ℂ
  nonsingular : ∀ ξ, (form ξ).det ≠ 0
  integral : ∀ v ξ, (prime v).Coprime (f.level ξ) →
    ∀ x ∈ f.atTwist (conjugate v) ξ, ∀ y ∈ f.atTwist v ξ,
      value v (Star.star x ⬝ᵥ form ξ *ᵥ y) ≤ 1
  γ : f.Twist → ℂ
  nonzero : ∀ ξ, γ ξ ≠ 0
  auxiliary : Set (Vec t)
  span : Submodule.span ℂ auxiliary = ⊤
  scaled : ∀ v ξ, (prime v).Coprime (f.level ξ) →
    ∀ z ∈ auxiliary, γ ξ • z ∈ f.atTwist v ξ

def Pairing.twists (a : Pairing f) (d : Source W f unit) : Covolume.Twists d.data where
  above := above
  stable := stable
  conjugate := conjugate
  same _ := rfl
  star_value := star_value
  form v := a.form (a.choose v)
  nonsingular v := a.nonsingular (a.choose v)
  left v := f.atTwist (conjugate v) (a.choose v)
  right v := f.atTwist v (a.choose v)
  liftLeft v _ h := h (a.choose v) (a.allowed v)
  liftRight v _ h := h (a.choose v) (a.allowed v)
  integral v := a.integral v _ (a.allowed v)
  γ v := a.γ (a.choose v)
  nonzero v := a.nonzero (a.choose v)
  auxiliary := a.auxiliary
  span := a.span
  scaled v z hz := ⟨a.scaled (conjugate v) _ (a.allowed v) z hz, a.scaled v _ (a.allowed v) z hz⟩

end Inequality.Adic
end
