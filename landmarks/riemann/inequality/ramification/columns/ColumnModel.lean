import ColumnTest
import FromClasses

noncomputable section
namespace Inequality.Ramification.ColumnBounds
open Module Finset
open scoped Classical
open New Residues Contrast Real LinearMap Inequality.Isometry Stabilizers
open scoped InnerProductSpace

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) {t : ℕ} (W : System (Rank K a) t) (f : Adic.Family t)
    [Group (f.system W).G] [Fintype (f.system W).G]

/-- The lift and local data left after specifying the signed basis. -/
structure Lift (T I : Type) [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T] where
  ρ : Representation ℂ (f.system W).G T
  B : S →ₗ[ℂ] T
  translates : Translates ρ B
  factors : Fin 2 → Factor translates D.b
  data : Estimate I (fun g => hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2)
    D.b (finrank ℂ S) (finrank ℂ (range (both factors)))
  basis : range (both factors) ≃ₗ[ℂ] Vec t
  ranges : ∀ g, ((f.system W).maps g).range =
    (basis.toLinearMap ∘ₗ ((both factors).rangeRestrict ∘ₗ ρ g ∘ₗ B) ∘ₗ restriction K a.translate).range
  rates : Divisibility.Rates
  budget : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
    ∑ l ∈ U, rates.error l * log l ≤ D.f * D.a * D.logB ^ 3
  primes : ∀ l ∈ rates.support, (l : ℝ) < D.x₁ ∨ l = D.N
  raw : W.G → (Vec (Rank K a) →ₗ[ℂ] Vec t)
  normalized : ∀ g, W.maps g = rates.scalar • raw g
  chain : ∀ v, Divisibility.Chain (f.system W) (f.localData v) rates (finrank ℂ S) raw

variable (card : ∀ i, Nat.card (K i) = D.N)

def cut : Cut D (restriction K a.translate) :=
  a.restrict D _ (generators K card) (count K card).le (orders K card)
    ((equations K a.translate).cycles K card a.translate _)

def model (boundLog : 45 ≤ D.logB) {T I : Type} [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (positive : 0 < finrank ℂ S) (lift : Lift K a W f T I) (mem : Integral K a W) :
    Model D W f S T I (Measurements a) (restriction K a.translate) (cut K a card) :=
  { lift with
    injective := injective K a.translate
    positive := positive
    lattice := lattice a
    measure := measure a
    stable := stable a (generators K card)
    inside := mem.inside K a W
    generators := Set.range (units a)
    spans := (units a).span_eq
    small := by
      rintro _ ⟨p, rfl⟩
      refine ⟨unit_integral a p, fun σ => ?_⟩
      rw [unit_size, mul_one]
      have length : (cut K a card).actions.length = D.f :=
        (List.length_map a.translate).trans (count K card)
      rw [length]
      exact Contrast.bound boundLog }

end Inequality.Ramification.ColumnBounds
end
