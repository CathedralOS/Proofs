import GaugePresentation
import HeckeRealization
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Arithmetic
open Module Finset
open scoped Classical ComplexOrder
open New Residues Contrast ColumnBounds Real LinearMap Inequality.Isometry Stabilizers
open Adic.Metrics

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    {K : Fin D.f → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {a : Scalars (UnitsAt K) X S}

/-- The tower fixes the target coordinates. Only the source map,
    its estimates, prime data and main term remain in the presentation. -/
structure TowerPresentation (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (G T I : Type) [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {t : ℕ} (u : Tower t) where
  ρ : Representation ℂ G T
  B : S →ₗ[ℂ] T
  translates : Translates ρ B
  factors : Fin 2 → Factor translates D.b
  data : Estimate I (fun g => hilbertSchmidtNorm (B.adjoint ∘ₗ ρ g ∘ₗ B) ^ 2)
    D.b (finrank ℂ S) (finrank ℂ (range (both factors)))
  basis : range (both factors) ≃ₗ[ℂ] Vec t
  rates : Divisibility.Rates
  budget : ∀ U : Finset ℕ, (∀ l ∈ U, l.Prime) →
    ∑ l ∈ U, rates.error l * log l ≤ D.f * D.a * D.logB ^ 3
  primes : ∀ l ∈ rates.support, (l : ℝ) < D.x₁ ∨ l = D.N
  main : ℝ
  sign : 0 ≤ main

namespace TowerPresentation
variable {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {t : ℕ} {u : Tower t} (d : TowerPresentation K a G T I u) (lattice : AddSubgroup S)

def presentation : Presentation K a G T I t :=
  { d with
    k := u.k u.base
    lift := (u.eval u.base).lift.toLin'
    matrix := (u.eval u.base).rows.gram ℂ
    positive := (u.eval u.base).rows.positive }

abbrev system := target K a lattice u.family d.presentation

theorem fixed_target : u.system (d.system lattice) = d.system lattice := rfl

theorem size (x : Vec t) (σ : ℂ ≃+* ℂ) : (d.system lattice).size x σ = u.energy x σ :=
  Tower.size (u := u) (d.system lattice) x σ

def hecke {aux : u.Auxiliary} (inputs : Tower.Inputs D (d.system lattice) u aux)
    (h : Rallis u D.m inputs.single inputs.chain.scalar) :
    Adic.Hecke.SystemData D (target K a lattice u.family d.presentation) u.family :=
  inputs.realize h

open Lean

run_cmd do
  for name in #[``fixed_target, ``size, ``hecke] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name} in {axioms}"
  logInfo "Verified the presentation and Hecke data use the same tower"

end TowerPresentation
end Inequality.Ramification.Arithmetic
end
