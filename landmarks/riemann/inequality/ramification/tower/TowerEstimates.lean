import MinorCriterion
import JointProbes
import TowerPresentation
import CommonProbes

noncomputable section
namespace Inequality.Ramification.Arithmetic
open LinearMap Module Real Adic.Metrics
open New Quadratic.Level Quadratic.Level.Finite Definite Denominators Residues Contrast
open scoped Classical
open _root_.Inequality.Ramification.Symmetric Frames Localize Divisibility.Colength Divisibility.Minors
attribute [local instance] Quadratic.Level.residueClass adelicStar reductionAction

inductive Realized {P : Parameters} {cutoff : Parameters → ℝ}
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
        Rallis u D.m data.single data.chain.scalar)
      (divided : ∀ g ξ, ∀ φ ∈ a.common (a.γ ξ), ∀ p, Cleared d.rates
        (φ (onSource D hl d.presentation g ((toForms D hl).symm (generator D hl (chosen D hl) p))) /
          liftInteger D (divisor D hl p.1)))
      (inside : ∀ v, Adic.prime v ∈ d.rates.support → Divisibility.Minors.Levels v (u.joint v) ∧
        u.Small v (sourceLattice D hl) (d.system (gauge D hl)) d.rates
          (finrank ℂ (NormSpace D hl)) (raw _ _ d.presentation))
      (check : letI := Quadratic.fields cutoff
        ∀ g σ p, Fintype.card (Contrast.Index (residue D) (chart D hl)) *
          u.energy (raw _ _ d.presentation g (Contrast.basis _ _ p)) σ ≤
        exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
          D.f * D.a * D.logB ^ 3)))

theorem Realized.tested {P : Parameters} {cutoff : Parameters → ℝ}
    {D : @Data P (Quadratic.fields cutoff)}
    {hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D}
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)]
    (h : Realized D hl) : Tested D hl := by
  cases h with
  | intro u d a data series divided inside check =>
    refine .intro u.family d.presentation (fun ξ => a.common (a.γ ξ))
      (fun v _ => a.detectAt v) divided
      (fun v hv => u.localTests v _ _ _ _ _ a (inside v hv).1 (inside v hv).2)
      ?_ (d.hecke (gauge D hl) data series)
    intro g σ p
    rw [d.size (gauge D hl)]
    exact check g σ p

end Inequality.Ramification.Arithmetic
end
