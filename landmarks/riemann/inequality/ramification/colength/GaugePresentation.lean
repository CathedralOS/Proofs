import LatticeProbes
import PullbackFree

noncomputable section
namespace Inequality.Ramification.Arithmetic
open Module Finset
open scoped Classical ComplexOrder
open New Residues Contrast ColumnBounds Real LinearMap Inequality.Isometry Stabilizers

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (lattice : AddSubgroup S)

def pull : AddSubgroup (Vec (Rank K a)) :=
  lattice.comap (restriction K a.translate).toAddMonoidHom

/-- Specify one map by its factorization. All local matrices and
    archimedean estimates refer to this same map. -/
structure Presentation (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (G T I : Type) [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T] (t : ℕ) where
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
  k : ℕ
  lift : Vec t →ₗ[ℂ] Vec k
  matrix : Matrix (Fin k) (Fin k) ℂ
  positive : matrix.PosDef
  main : ℝ
  sign : 0 ≤ main

variable {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {t : ℕ} (f : Adic.Family t) (d : Presentation K a G T I t)

def raw (g : G) : Vec (Rank K a) →ₗ[ℂ] Vec t :=
  d.basis.toLinearMap ∘ₗ ((both d.factors).rangeRestrict ∘ₗ d.ρ g ∘ₗ d.B) ∘ₗ
    restriction K a.translate

abbrev target : System (Rank K a) t where
  G := G
  maps g := d.rates.scalar • raw K a d g
  integral := pull K a lattice
  places := Divisibility.places Adic.prime f.localData
  k := d.k
  lift := d.lift
  matrix := d.matrix
  positive := d.positive.posSemidef
  main := d.main
  sign := d.sign

omit [Fintype X] [FiniteDimensional ℂ S] in
theorem normalized_range (r : Divisibility.Rates)
    (m : Vec (Rank K a) →ₗ[ℂ] Vec t) : range (r.scalar • m) = range m := by
  have ne : r.scalar ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    exact fun p hp => zpow_ne_zero _ (by exact_mod_cast (r.primes p hp).ne_zero)
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨r.scalar • x, map_smul m _ _⟩
  · rintro ⟨x, rfl⟩
    exact ⟨r.scalar⁻¹ • x, by rw [LinearMap.smul_apply, map_smul, smul_inv_smul₀ ne]⟩

local instance : Group (f.system (target K a lattice f d)).G := inferInstanceAs (Group G)
local instance : Fintype (f.system (target K a lattice f d)).G := inferInstanceAs (Fintype G)

variable [Module.Finite ℤ (pull K a lattice)] [Module.Free ℤ (pull K a lattice)]

def buildLift (cert : ∀ v, Divisibility.Colength.Certificate v (pull K a lattice)
    (target K a lattice f d) f d.rates (finrank ℂ S) (raw K a d)) :
    Lift K a (target K a lattice f d) f T I where
  ρ := d.ρ
  B := d.B
  translates := d.translates
  factors := d.factors
  data := d.data
  basis := d.basis
  ranges g := normalized_range K a d.rates (raw K a d g)
  rates := d.rates
  budget := d.budget
  primes := d.primes
  raw := raw K a d
  normalized _ := rfl
  chain v := Divisibility.Colength.realize v _ _ _ _ _ _ (fun _ h => h) (cert v)

inductive Presented (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (lattice : AddSubgroup S)
    [Module.Finite ℤ (pull K a lattice)] [Module.Free ℤ (pull K a lattice)] : Prop where
  | intro {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      {t : ℕ} (f : Adic.Family t) (d : Presentation K a G T I t)
      (cert : ∀ v, Divisibility.Colength.Certificate v (pull K a lattice)
        (target K a lattice f d) f d.rates (finrank ℂ S) (raw K a d))
      (check : ∀ g σ p, Fintype.card (Index K a) *
          (target K a lattice f d).size (raw K a d g (basis K a p)) σ ≤
        exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))
      (system : Adic.Hecke.SystemData D (target K a lattice f d) f)

theorem supply_lift (h : Presented K a lattice) : Inputs K a lattice := by
  cases h with
  | intro f d cert check system =>
    exact .intro (target K a lattice f d) f (buildLift K a lattice f d cert)
      (fun _ hv => hv) check system

end Inequality.Ramification.Arithmetic
end
