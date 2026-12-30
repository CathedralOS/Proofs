import ColumnInputs

noncomputable section
namespace Inequality.Ramification.Arithmetic
open Module Finset
open scoped Classical
open New Residues Contrast ColumnBounds Real

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (lattice : AddSubgroup S)

/-- The integral set of the analysis must contain the pullback of the gauge lattice.
    No closure of this larger set is required. -/
inductive Inputs (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) (lattice : AddSubgroup S) : Prop where
  | intro {t : ℕ} (W : System (Rank K a) t) (f : Adic.Family t)
      [Group (f.system W).G] [Fintype (f.system W).G] {T I : Type}
      [Fintype I] [Nonempty I]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (lift : Lift K a W f T I) (mem : ∀ v, restriction K a.translate v ∈ lattice → v ∈ W.integral)
      (check : ∀ g σ p, Fintype.card (Index K a) * W.size (lift.raw g (basis K a p)) σ ≤
        exp (D.x ^ 99 + (W.main - D.m * D.totalRemainder + 2 * lift.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))
      (system : Adic.Hecke.SystemData D W f)

theorem supply (card : ∀ i, Nat.card (K i) = D.N) (hl : 45 ≤ D.logB)
    (pos : 0 < finrank ℂ S) (data : Inputs K a lattice) {integral : Set (Vec (Rank K a))}
    (v : Short.Source integral (restriction K a.translate) (Measurements a)
      (D.f * D.a * D.logB ^ 3))
    (same : v.lattice = lattice)
    (steps : v.actions = (cut K a card).actions)
    (norm : v.measure = measure a) :
    Estimates D hl K card a (restriction K a.translate) (equations K a.translate) := by
  cases data with
  | intro W f lift mem check system =>
    let m : Model D W f S _ _ (Measurements a) (restriction K a.translate) (cut K a card) :=
      { lift with
        injective := injective K a.translate
        positive := pos
        lattice := v.lattice
        measure := v.measure
        stable := steps ▸ v.stable
        inside := fun y hy => mem y (same ▸ hy)
        generators := v.generators
        spans := v.spans
        small := by rw [← steps]; exact v.small }
    exact .intro W f m (estimates K a W (m.source hl) m.vectors norm check) system

end Inequality.Ramification.Arithmetic
end
