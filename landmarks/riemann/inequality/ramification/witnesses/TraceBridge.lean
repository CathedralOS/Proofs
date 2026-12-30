import PairWitness
import TraceRallis
import FromSelected

noncomputable section
namespace Inequality.Ramification.Arithmetic
open LinearMap Module Real Adic.Metrics
open New Quadratic.Level Quadratic.Level.Finite Definite Denominators Residues Contrast
open scoped Classical
open _root_.Inequality.Ramification.Symmetric Frames Localize Divisibility.Colength Divisibility.Minors
attribute [local instance] Quadratic.Level.residueClass adelicStar reductionAction

inductive Witnesses {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)] : Prop where
  | intro {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      {t : ℕ} (u : Tower t)
      (d : TowerPresentation (D := D) (residue D) (chart D hl) G T I u)
      (a : u.Auxiliary) (data : Tower.Inputs D (d.system (gauge D hl)) u a)
      (series : letI := Quadratic.fields cutoff
        TraceData u D.m data.single data.chain.scalar)
      (rows : ∀ v, a.pairPivot v (sourceLattice D hl) (d.system (gauge D hl)) d.rates
          (finrank ℂ (NormSpace D hl)) (raw _ _ d.presentation))
      (check : letI := Quadratic.fields cutoff
        ∀ g σ p, Fintype.card (Contrast.Index (residue D) (chart D hl)) *
          u.energy (raw _ _ d.presentation g (Contrast.basis _ _ p)) σ ≤
        exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))

theorem Witnesses.selected {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)]
    (h : Witnesses D hl) : TwoTwists D hl := by
  cases h with
  | @intro G T I _ _ _ _ _ _ _ _ u d a data series rows check =>
    let _ : Finite (d.system (gauge D hl)).G := inferInstanceAs (Finite G)
    exact .intro u d a data series.rallis
      (fun v => (a.pivot_iff v _ _ _ _ _).mp (rows v)) check

end Inequality.Ramification.Arithmetic
end
