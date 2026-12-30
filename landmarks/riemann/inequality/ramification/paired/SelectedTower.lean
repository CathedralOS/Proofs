import SelectedSystem
import MinorCriterion
import Lean.Util.CollectAxioms

noncomputable section
namespace Inequality.Ramification.Arithmetic
open Module Real Adic.Metrics
open New Quadratic.Level Quadratic.Level.Finite Definite Denominators Residues Contrast
open scoped Classical
open _root_.Inequality.Ramification.Symmetric Frames Localize Divisibility.Colength
attribute [local instance] Quadratic.Level.residueClass adelicStar reductionAction

theorem selectedCost {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    [Fintype (standardLevel D hl).Points]
    [Module.Finite ℤ (sourceLattice D hl)] [Module.Free ℤ (sourceLattice D hl)]
    {G T I : Type} [Group G] [Fintype G] [Fintype I] [Nonempty I]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {t : ℕ} (u : Tower t)
    (d : TowerPresentation (D := D) (residue D) (chart D hl) G T I u)
    (a : u.Auxiliary) (data : Tower.Inputs D (d.system (gauge D hl)) u a)
    (series : letI := Quadratic.fields cutoff
      Rallis u D.m data.single data.chain.scalar)
    (cert : ∀ v, Certificate v (sourceLattice D hl) (d.system (gauge D hl))
      (u.family.selected a.choose) d.rates (finrank ℂ (NormSpace D hl)) (raw _ _ d.presentation))
    (check : letI := Quadratic.fields cutoff
      ∀ g σ p, Fintype.card (Contrast.Index (residue D) (chart D hl)) *
        u.energy (raw _ _ d.presentation g (Contrast.basis _ _ p)) σ ≤
      exp (D.x ^ 99 + (d.main - D.m * D.totalRemainder + 2 * d.rates.totalGain +
        D.f * D.a * D.logB ^ 3))) :
    letI := Quadratic.fields cutoff
    D.m * D.totalRemainder ≤ Adaptive.coefficient * (D.f * D.a * D.logB ^ 4) := by
  let _ := Quadratic.fields cutoff
  have pos : 0 < finrank ℂ (NormSpace D hl) := by
    rw [((standardLevel D hl).realization (sourceAction D)).finrank_eq]
    obtain ⟨_, _, _, positive, _⟩ := source_bounds D hl
    exact positive
  let v := gaugeSource D hl (Pairing.frames D hl) (FrameCost.width_le D hl)
    (FrameCost.frame_budget D hl 5 (by decide))
  exact d.selectedCost (gauge D hl) (Quadratic.Level.card D) hl pos v rfl rfl rfl
    data series cert check

open Lean
run_cmd do
  let axs ← collectAxioms ``selectedCost
  unless axs.all #[``Classical.choice, ``Quot.sound, ``propext].contains do
    throwError "Unexpected axioms {axs}"
  logInfo "Verified the adaptive coefficient with two chosen twists at each place"

end Inequality.Ramification.Arithmetic
end
