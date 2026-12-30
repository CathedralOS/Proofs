import Gram
import Index

noncomputable section
namespace Inequality
open Module Submodule Finset Matrix Real
open scoped ComplexOrder

abbrev Vec (n : ℕ) := Fin n → ℂ

-- Work in bases of the source, target and lifted space.
structure System (s t : ℕ) where
  G : Type
  maps : G → (Vec s →ₗ[ℂ] Vec t)
  integral : Set (Vec s)
  places : Places (Vec t)
  k : ℕ
  lift : Vec t →ₗ[ℂ] Vec k
  matrix : Matrix (Fin k) (Fin k) ℂ
  positive : matrix.PosSemidef
  main : ℝ
  sign : 0 ≤ main

namespace System
variable {s t : ℕ} (W : System s t)

def coord (σ : ℂ ≃+* ℂ) (v : Vec t) : Vec W.k := σ ∘ W.lift v

def size (v : Vec t) (σ : ℂ ≃+* ℂ) : ℝ :=
  (star (W.coord σ v) ⬝ᵥ W.matrix *ᵥ W.coord σ v).re

def gram {n : ℕ} (y : Fin n → Vec t) (σ : ℂ ≃+* ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  let C := (Matrix.of (W.coord σ ∘ y))ᵀ
  Cᴴ * W.matrix * C

def Covolume {n : ℕ} (y : Fin n → Vec t) (c : ℝ) : Prop :=
  ∀ σ, ‖(W.gram y σ).det‖ ≤ exp c

theorem covolume {n : ℕ} (y : Fin n → Vec t) (h : ℝ)
    (bound : ∀ i σ, W.size (y i) σ ≤ exp h) : W.Covolume y (n * h) := by
  intro σ
  have pos : (W.gram y σ).PosSemidef := W.positive.conjTranspose_mul_mul_same _
  apply uniformGram pos
  intro i
  simpa [gram, size, Matrix.mul_assoc, Matrix.mul_apply, dotProduct, mulVec, Function.swap] using bound i σ

def short (r loss : ℝ) : Set (Vec s) :=
  {v ∈ W.integral | ∀ g σ, W.size (W.maps g v) σ ≤ exp (W.main - r + loss)}

-- Project the two spanning inputs, the single-translate index bound,
-- and the lower bound for long families onto the same data.
structure Bounds (b r loss unit : ℝ) : Prop where
  span : Submodule.span ℂ (W.short r loss) = ⊤
  enough : 0 < t ∧ ∃ u : Finset W.G,
    (u.card : ℝ) * s ≤ 5 * t * log (1 + 2 * b ^ 2) ∧
    (1 - 4 / b ^ 2) * t ≤ finrank ℂ ↥(⨆ g ∈ u, (W.maps g).range)
  single : ∀ g, ∀ {I : Type} [Fintype I] (y : I → Vec t),
    (∀ i, y i ∈ W.maps g '' W.integral) → W.places.Index y (s * (2 * unit))
  long : ∀ {n : ℕ} {y : Fin n → Vec t} {δ c : ℝ},
    LinearIndependent ℂ y → (1 - 4 / b ^ 2) * t ≤ n →
    W.places.Index y δ → W.Covolume y c → t * (W.main - 3 * loss) ≤ c + 2 * δ

theorem selected {b r loss unit : ℝ} (h : W.Bounds b r loss unit) (hu : 0 ≤ unit) :
    0 < t ∧ ∃ n : ℕ, n ≤ t ∧ (1 - 4 / b ^ 2) * t ≤ n ∧
      t * (W.main - 3 * loss) ≤ n * (W.main - r + loss) +
        2 * (t * (10 * log (1 + 2 * b ^ 2) * unit)) := by
  obtain ⟨ht, u, hcard, hfill⟩ := h.enough
  let images := ⋃ g ∈ u, W.maps g '' W.short r loss
  have spanEq : span ℂ images = ⨆ g ∈ u, (W.maps g).range := by
    simp only [images, span_iUnion₂, span_image, h.span, Submodule.map_top]
  let n := finrank ℂ (span ℂ images)
  obtain ⟨y, hy, _, independent⟩ := exists_fun_fin_finrank_span_eq ℂ images
  have many : (1 - 4 / b ^ 2) * t ≤ n := by unfold n; rwa [spanEq]
  have small : n ≤ t := by simpa [n, Vec] using independent.fintype_card_le_finrank
  have chosen (i : Fin n) : ∃ g ∈ u, y i ∈ W.maps g '' W.short r loss := by
    simpa only [images, Set.mem_iUnion, exists_prop] using hy i
  have cov : W.Covolume y (n * (W.main - r + loss)) := by
    apply W.covolume
    intro i σ
    obtain ⟨g, _, v, ⟨_, hv⟩, eq⟩ := chosen i
    rw [← eq]
    exact hv g σ
  have full (i : Fin n) : ∃ g ∈ u, y i ∈ W.maps g '' W.integral := by
    obtain ⟨g, hg, v, ⟨hv, _⟩, eq⟩ := chosen i
    exact ⟨g, hg, v, hv, eq⟩
  have index := Places.union (image := fun g => W.maps g '' W.integral) u h.single y full
  refine ⟨ht, n, small, many, (h.long independent many index cov).trans ?_⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcard (mul_nonneg zero_le_two hu)).trans_eq (by ring)

end System
end Inequality
end
