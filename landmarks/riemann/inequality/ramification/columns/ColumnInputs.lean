import ColumnModel

noncomputable section
namespace Inequality.Ramification.ColumnBounds
open Module Finset
open scoped Classical
open New Residues Contrast Real

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S)

/-- Keep the same lift and Hecke system. Require the projected bound
    only for the explicit signed columns, at every twist and translate. -/
inductive Inputs (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    (a : Scalars (UnitsAt K) X S) : Prop where
  | intro {t : ℕ} (W : System (Rank K a) t) (f : Adic.Family t)
      [Group (f.system W).G] [Fintype (f.system W).G] {T I : Type}
      [Fintype I] [Nonempty I]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (lift : Lift K a W f T I) (mem : Integral K a W)
      (check : ∀ g σ p, Fintype.card (Index K a) * W.size (lift.raw g (basis K a p)) σ ≤
        exp (D.x ^ 99 + (W.main - D.m * D.totalRemainder + 2 * lift.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))
      (system : Adic.Hecke.SystemData D W f)

theorem assemble (card : ∀ i, Nat.card (K i) = D.N) (hl : 45 ≤ D.logB)
    (pos : 0 < finrank ℂ S) (data : Inputs K a) :
    Estimates D hl K card a (restriction K a.translate) (equations K a.translate) := by
  cases data with
  | intro W f lift mem check system =>
    let m := model K a W f card hl pos lift mem
    exact .intro W f m (estimates K a W (m.source hl) m.vectors rfl check) system

end Inequality.Ramification.ColumnBounds
end
