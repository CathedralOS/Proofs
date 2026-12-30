import GeneratorHeight
import ColumnModel

noncomputable section
namespace Inequality.Ramification.Symmetric
open Levels Contrast Finset
open scoped Classical

variable {H Z G : Type} [Group H] [Group Z] [CommGroup G] [Fintype G]
    {L : Levels H} (R : Reduction L Z G) {n : ℕ}
    (ρ : Representation ℂ L.rational (Vec n)) [Fintype L.Points]

theorem chart_mass (σ : ℂ ≃+* ℂ) (v : L.Hilbert n)
    (fixed : ∀ g, mass (σ ∘ (L.realization ρ v).val g) =
      mass (σ ∘ (L.realization ρ v).val (L.point g).out)) :
    let _ := R.action
    let a := R.coordinates ρ (L.realization ρ)
    ‖measure a σ v‖ ^ 2 = ∑ c : L.Points, mass (σ ∘ (L.realization ρ v).val c.out) := by
  let _ := R.action
  let a := R.coordinates ρ (L.realization ρ)
  let f := L.realization ρ v
  change ‖measure a σ v‖ ^ 2 = ∑ c : L.Points, mass (σ ∘ f.val c.out)
  rw [measure_sq, Fintype.sum_prod_type]
  let M := fun x : L.Points => mass (σ ∘ f.val x.out)
  rw [← Equiv.sum_comp (visit a.free) M, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro q _
  change mass (σ ∘ (L.realization ρ ((L.realization ρ).symm
      (R.onForms ρ u f))).val q.out.out) = _
  rw [LinearEquiv.apply_symm_apply]
  exact fixed (q.out.out * R.scalar (R.lift u))

end Inequality.Ramification.Symmetric
end
