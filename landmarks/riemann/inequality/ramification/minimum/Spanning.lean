import LatticeMinimum

noncomputable section
namespace Inequality.Ramification.Minimum
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Frames Matrix
open scoped Matrix
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

/-- Coordinate box at every complex embedding. -/
def box (X : Ambient D) (B : ℝ) : Set (Vector D) :=
  {v | Inside D X v ∧ ∀ σ : E D →+* ℂ, ∀ i, ‖σ (v i)‖ ≤ B}

theorem extract {B : ℝ}
    (span : ∀ X : Ambient D, Submodule.span (E D) (box D X B) = ⊤) :
    ShortBases D B := by
  intro X
  have dim : Module.finrank (E D) (Submodule.span (E D) (box D X B)) = width D := by
    rw [span X, finrank_top]
    change Module.finrank (E D) (Fin (width D) → E D) = width D
    rw [Module.finrank_pi, Fintype.card_fin]
  have choose := Submodule.exists_fun_fin_finrank_span_eq (E D) (box D X B)
  rw [dim] at choose
  obtain ⟨f, hf, _, independent⟩ := choose
  let Y : Matrix (Fin (width D)) (Fin (width D)) (E D) := Matrix.of fun i j => f j i
  have unit : IsUnit Y := Matrix.linearIndependent_col_iff_isUnit.mp independent
  refine ⟨unit.unit, ?_, ?_⟩
  · exact fun i j => (hf j).1 i
  · exact fun σ i j => (hf j).2 σ i

/-- A transference statement suffices. Failure of a fixed box to
    span would force a short nonzero vector in the moved lattice. -/
def Transference (B : ℝ) : Prop :=
  ∀ X : Ambient D, Submodule.span (E D) (box D X B) ≠ ⊤ →
    ∃ v : Vector D, Inside D X v ∧ v ≠ 0 ∧ ∀ σ, energy D σ v < 1

theorem short {B : ℝ} (h : Transference D B) : ShortBases D B := by
  apply extract
  intro X
  by_contra proper
  obtain ⟨v, hv, ne, small⟩ := h X proper
  obtain ⟨σ, hl⟩ := lower D hv ne
  exact (small σ).not_ge hl

end Inequality.Ramification.Minimum
end
