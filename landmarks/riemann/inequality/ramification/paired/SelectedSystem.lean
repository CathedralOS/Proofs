import TowerPresentation
import SelectedCost

noncomputable section
namespace Inequality.Ramification.Arithmetic.TowerPresentation
open New Residues Contrast ColumnBounds Real LinearMap Module
open Adic.Metrics Divisibility.Colength
open scoped Classical

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    {K : Fin D.f → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    {a : Scalars (UnitsAt K) X S}
    {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {t : ℕ} {u : Tower t} (d : TowerPresentation K a G T I u) (lattice : AddSubgroup S)
    [Module.Finite ℤ (pull K a lattice)] [Module.Free ℤ (pull K a lattice)]

/-- The original metric and Hecke estimates, with colength certified
    only on the intersection of the two chosen local lattices. -/
theorem selectedCost (card : ∀ i, Nat.card (K i) = D.N) (hl : 45 ≤ D.logB)
    (pos : 0 < finrank ℂ S) {integral : Set (Vec (Rank K a))}
    (v : Short.Source integral (restriction K a.translate) (Measurements a)
      (D.f * D.a * D.logB ^ 3))
    (same : v.lattice = lattice) (steps : v.actions = (cut K a card).actions)
    (norm : v.measure = measure a) {aux : u.Auxiliary}
    (data : Tower.Inputs D (d.system lattice) u aux)
    (series : Rallis u D.m data.single data.chain.scalar)
    (cert : ∀ w, Certificate w (pull K a lattice) (d.system lattice)
      (u.family.selected aux.choose) d.rates (finrank ℂ S) (raw K a d.presentation))
    (check : ∀ g σ p, Fintype.card (Index K a) *
        u.energy (raw K a d.presentation g (Contrast.basis K a p)) σ ≤
      exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
        D.f * D.a * D.logB ^ 3))) :
    D.m * D.totalRemainder ≤ Adaptive.coefficient * (D.f * D.a * D.logB ^ 4) := by
  let W := d.system lattice
  let f := u.family.selected aux.choose
  let grp : Group (f.system W).G := (inferInstance : Group G)
  let count : Fintype (f.system W).G := (inferInstance : Fintype G)
  let m : Model D W f S T I (Measurements a) (restriction K a.translate) (cut K a card) :=
    { d with
      injective := injective K a.translate
      positive := pos
      ranges g := normalized_range K a d.rates (raw K a d.presentation g)
      lattice := v.lattice
      measure := v.measure
      stable := steps ▸ v.stable
      inside := by
        intro y hy
        change restriction K a.translate y ∈ lattice
        exact same ▸ hy
      generators := v.generators
      spans := v.spans
      small := by rw [← steps]; exact v.small
      raw := raw K a d.presentation
      normalized _ := rfl
      chain w := realize w _ W f _ _ _ (fun _ h => h) (cert w) }
  have test : Test K a W (m.source hl) (D.m * D.totalRemainder) D.x := by
    intro g σ p
    have eq := d.size lattice ((m.source hl).raw g (Contrast.basis K a p)) σ
    exact (congrArg (fun z : ℝ => (Fintype.card (Index K a) : ℝ) * z) eq).trans_le (check g σ p)
  exact @Adaptive.selectedCost (Rank K a) t W u.family P fields D (d.hecke lattice data series)
    hl grp count S T I (Measurements a) _ _ _ _ _ _ _ _ _ (m.action hl) (m.source hl)
    rfl m.primes m.vectors (estimates K a W (m.source hl) m.vectors norm test)

end Inequality.Ramification.Arithmetic.TowerPresentation
end
