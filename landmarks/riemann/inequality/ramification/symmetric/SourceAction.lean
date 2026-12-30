import SymmetricPower
import ReindexAction
import WeightPlaces

noncomputable section
namespace Inequality.Ramification.Symmetric
open Matrix
open scoped Matrix
open New Quadratic.Level Quadratic.Level.Finite Definite Module Denominators Weights
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))

abbrev BasisIndex := (τ : Label D) → Sym (Fin (width D)) (degree D τ)

def enumerate : Fin (Fintype.card (Index D)) ≃ BasisIndex D :=
  (Fintype.equivFin (Index D)).symm.trans (Equiv.piCongrRight fun τ => (symEquiv D τ).symm)

/-- Take the entrywise conjugate at each labeled embedding, including
    degree zero factors so the indexing stays uniform. -/
def factor (τ : Label D) :
    (standard D).rational →* Matrix.unitaryGroup (Sym (Fin (width D)) (degree D τ)) ℂ :=
  (symPower (width D) (degree D τ)).comp
    (Coefficients.atEmbedding D ((starRingEnd ℂ).comp (complexAt D τ)))

def sourceAction : Representation ℂ (standard D).rational (Vec (Fintype.card (Index D))) :=
  Coefficients.action ((relabel (enumerate D)).comp (productAction (factor D)))

variable (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)

theorem source_mass : (standardLevel D hl).PreservesMass (sourceAction D) :=
  Coefficients.preserves (standardLevel D hl) _

theorem source_dimension :
    finrank ℂ ((standardLevel D hl).forms (sourceAction D)) =
      Nat.card (standardLevel D hl).Points * ((width D + longOrder D - 1).choose (longOrder D)) ^
        towerDeg (@Data.towerExp P (Quadratic.fields cutoff) D) := by
  exact (Coefficients.dimension D hl (sourceAction D)).trans (congrArg (_ * ·) (card_index D))

theorem source_bounds :
    ∃ r : ℕ, 0 < r ∧ Uniform D r ∧
      0 < finrank ℂ ((standardLevel D hl).forms (sourceAction D)) ∧
      finrank ℂ ((standardLevel D hl).forms (sourceAction D)) ≤
        capacity D (r : O D) * Fintype.card (Index D) :=
  Coefficients.dimension_bounds D hl _ (index_pos D hl)

end Inequality.Ramification.Symmetric
end
