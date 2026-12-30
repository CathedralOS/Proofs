import Cut
import FromHecke

noncomputable section
namespace Inequality.Ramification
open New Module LinearMap Real Inequality.Isometry Stabilizers
open scoped InnerProductSpace

variable {s t : ℕ} {P : Parameters} {fields : Construction.Fields}

/-- All three uses of the restriction share one cut and one full dimension. -/
structure Model (D : @Data P fields) (W : System s t) (f : Adic.Family t)
    [Group (f.system W).G] [Fintype (f.system W).G] (S T I E : Type)
    [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (cut : Vec s →ₗ[ℂ] S) (restriction : Cut D cut) where
  injective : Function.Injective cut
  positive : 0 < finrank ℂ S
  ρ : Representation ℂ (f.system W).G T
  B : S →ₗ[ℂ] T
  translates : Translates ρ B
  factors : Fin 2 → Factor translates D.b
  data : Estimate I (fun g => hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2)
    D.b (finrank ℂ S) (finrank ℂ (range (both factors)))
  basis : range (both factors) ≃ₗ[ℂ] Vec t
  ranges : ∀ g, ((f.system W).maps g).range =
    (basis.toLinearMap ∘ₗ ((both factors).rangeRestrict ∘ₗ ρ g ∘ₗ B) ∘ₗ cut).range
  lattice : AddSubgroup S
  measure : (ℂ ≃+* ℂ) → S →+ E
  stable : Short.Stable lattice measure restriction.actions
  inside : ∀ v, cut v ∈ lattice → v ∈ W.integral
  generators : Set S
  spans : Submodule.span ℂ generators = ⊤
  small : ∀ v ∈ generators, v ∈ lattice ∧
    ∀ σ, 4 ^ restriction.actions.length * ‖measure σ v‖ ^ 2 ≤ exp (D.f * D.a * D.logB ^ 3)
  rates : Divisibility.Rates
  budget : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
    ∑ l ∈ U, rates.error l * log l ≤ D.f * D.a * D.logB ^ 3
  primes : ∀ l ∈ rates.support, (l : ℝ) < D.x₁ ∨ l = D.N
  raw : W.G → (Vec s →ₗ[ℂ] Vec t)
  normalized : ∀ g, W.maps g = rates.scalar • raw g
  chain : ∀ v, Divisibility.Chain (f.system W) (f.localData v) rates (finrank ℂ S) raw

variable {D : @Data P fields} {W : System s t} {f : Adic.Family t}
  [Group (f.system W).G] [Fintype (f.system W).G] {S T I E : Type}
  [Fintype I] [Nonempty I] [NormedAddCommGroup E]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {cut : Vec s →ₗ[ℂ] S} {restriction : Cut D cut}
  (m : Model D W f S T I E cut restriction)

def Model.action (hl : 45 ≤ D.logB) : Isometry.Data (f.system W) D.b S T I :=
  { m with cut := cut, codim := restriction.codim hl }

def Model.vectors : Short.Source W.integral cut E (D.f * D.a * D.logB ^ 3) :=
  { m with actions := restriction.actions, range := restriction.range_eq }

def Model.source (hl : 45 ≤ D.logB) : Adic.Source W f (D.f * D.a * D.logB ^ 3) :=
  { m with
    full := finrank ℂ S
    omitted := (D.b ^ 8)⁻¹
    half := by
      have hb : 2 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
      exact (inv_le_inv₀ (pow_pos (exp_pos _) _) (by norm_num)).mpr
        (hb.trans (le_self_pow₀ (by linarith) (by decide)))
    dimension := by linarith only [restriction.codim hl] }

end Inequality.Ramification
end
