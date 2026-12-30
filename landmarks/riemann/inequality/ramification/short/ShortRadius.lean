import RealFrames
import ArchDimension

noncomputable section
namespace Inequality.Ramification.Pairing
open New NumberField Quadratic.Level Quadratic.Level.Finite Definite Minimum
open LinearMap.BilinForm
open scoped Classical InnerProductSpace
attribute [local instance] Quadratic.Level.residueClass adelicStar

variable {P : Parameters} {cutoff : Parameters → ℝ}
    (D : @Data P (Quadratic.fields cutoff))
    (hl : 45 ≤ @Data.logB P (Quadratic.fields cutoff) D)
    (dual : ∀ X : Ambient D, ∀ y ∈ dualSubmodule (innerₗ (Space D)) (lattice D X),
      y ≠ 0 → 1 / (FrameCost.conductor D : ℝ) ≤ ‖y‖)

include hl in
private theorem of_coordinates {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Module.Finite ℝ H]
    (S : Submodule ℝ H)
    (h : let _ := Quadratic.fields cutoff; Module.finrank ℝ S ≤ 2 * D.f * width D)
    (σ : E D →+* ℂ) (read : Fin (width D) → H →ₗ[ℝ] ℂ) (p : Minimum.Vector D → S)
    (coord : ∀ v i, read i (p v).val = σ (v i))
    (size : ∀ v (τ : E D →+* ℂ) i, ‖τ (v i)‖ ≤ ‖(p v).val‖)
    (L : Ambient D → Submodule ℤ S)
    (mem : ∀ X u, u ∈ L X → ∃ v, Inside D X v ∧ p v = u)
    (bound : ∀ X : Ambient D, ∀ y ∈ dualSubmodule (innerₗ S) (L X),
      y ≠ 0 → 1 / (FrameCost.conductor D : ℝ) ≤ ‖y‖) :
    Frames.ShortBases D (improvedRadius D) :=
  real_frames D hl (U := S) h σ (fun i => (read i).comp S.subtype) p coord size L mem bound

private theorem read_coordinate (σ : Places D) (v : Minimum.Vector D) (i : Fin (width D)) :
    (place D v).val (σ,i) = σ (v i) := rfl

private theorem size_coordinate (v : Minimum.Vector D) (τ : E D →+* ℂ)
    (i : Fin (width D)) : ‖τ (v i)‖ ≤ ‖(place D v).val‖ := coordinate_le D v τ i

private def readAt {I : Type} [Fintype I] (i : I) : EuclideanSpace ℂ I →ₗ[ℝ] ℂ where
  toFun z := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hl dual

private theorem with_place (σ : Places D) : Frames.ShortBases D (improvedRadius D) :=
  of_coordinates D hl (Space D) (dimension D) σ.toRingHom
    (fun i => readAt (σ, i)) (place D)
    (read_coordinate D σ) (size_coordinate D) (lattice D) (fun X u => (mem_lattice D X u).mp) dual

theorem short_improved : Frames.ShortBases D (improvedRadius D) :=
  with_place D hl dual IsAlgClosed.lift
theorem short_half : Frames.ShortBases D (FrameCost.radius D / 2) :=
  enlarge D (improved_le_half D hl) (short_improved D hl dual)

theorem short_bases : Frames.ShortBases D (FrameCost.radius D) :=
  enlarge D (half_le_self (by unfold FrameCost.radius; positivity)) (short_half D hl dual)

end Inequality.Ramification.Pairing
end
