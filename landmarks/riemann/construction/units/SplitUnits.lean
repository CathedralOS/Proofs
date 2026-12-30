import Coordinate
import LevelCRT
import Mathlib.Algebra.Group.Pi.Units

noncomputable section
namespace Quadratic.Level.Split

variable {G H : Type} [CommGroup G] [CommGroup H]
    (σ : G →* G) (e : G ≃* H × H) (swap : ∀ x, e (σ x) = (e x).swap)

def normOne : Subgroup G := ((MonoidHom.id G) * σ).ker

include swap in
theorem member (x : G) : x ∈ normOne σ ↔ (e x).1 * (e x).2 = 1 := by
  change x * σ x = 1 ↔ _
  rw [← e.injective.eq_iff, map_mul, swap, map_one]
  constructor
  · exact fun h => congrArg Prod.fst h
  · intro h
    exact Prod.ext h ((mul_comm _ _).trans h)

def project : normOne σ →* H :=
  ((MonoidHom.fst H H).comp e.toMonoidHom).comp (normOne σ).subtype

include swap in
theorem injective : Function.Injective (project σ e) := by
  intro x y h
  apply Subtype.ext
  exact Transported.norm_coordinate G H (fun a => (e a).1) (fun a => (e a).2)
    (· * ·) 1 Eq Eq (fun _ _ h₁ h₂ => e.injective (Prod.ext h₁ h₂))
    (fun _ _ _ => Eq.trans) (fun _ _ => Eq.symm)
    (fun _ _ c => congrArg (· * c)) (fun _ _ _ => mul_left_cancel)
    x y ((member σ e swap x).mp x.property) ((member σ e swap y).mp y.property) h

include swap in
theorem surjective : Function.Surjective (project σ e) := by
  intro a
  let x := e.symm (a, a⁻¹)
  have coords : e x = (a, a⁻¹) := e.apply_symm_apply _
  have norm := (member σ e swap x).mpr (by rw [coords]; exact mul_inv_cancel _)
  exact ⟨⟨x, norm⟩, congrArg Prod.fst coords⟩

def equivalence (swap : ∀ x, e (σ x) = (e x).swap) : normOne σ ≃* H :=
  MulEquiv.ofBijective (project σ e) ⟨injective σ e swap, surjective σ e swap⟩

end Quadratic.Level.Split
end
