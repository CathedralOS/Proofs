import FullCoordinates
import ClassTransport

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open Levels

variable {H Z G : Type} [Group H] [Group Z] [CommGroup G] [Fintype G]
    {L : Levels H} (R : Reduction L Z G) {n : ℕ}
    (ρ : Representation ℂ L.rational (Vec n)) [Fintype L.Points]

/-- Translated evaluation at a single representative per orbit retains
    the true Hilbert norm, even when translation twists the fibers. -/
theorem full_norm (h : L.PreservesMass ρ) (v : L.Hilbert n) :
    let _ := R.action
    let a := R.coordinates ρ (L.realization ρ)
    ∑ p : G × Fiber a, ‖full a v p‖ ^ 2 = ‖v‖ ^ 2 := by
  let _ := R.action
  let a := R.coordinates ρ (L.realization ρ)
  change ∑ p : G × Fiber a, ‖full a v p‖ ^ 2 = ‖v‖ ^ 2
  rw [Fintype.sum_prod_type, L.norm_formula ρ]
  let M := fun x : L.Points => mass ((L.realization ρ v).val x.out)
  rw [← Equiv.sum_comp (visit a.free) M, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro q _
  exact R.mass_shift ρ h u v q.out

end Inequality.Ramification.Contrast
end
