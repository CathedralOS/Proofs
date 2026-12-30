import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section
namespace Quadratic.Level.Adjoint
open Matrix

variable {R : Type} [CommRing R] {m n : Type} [Fintype m] [Fintype n]
  {ψ : AddChar R ℂ}

/-- A vector on the left defines a character of the image on the right. -/
def pairing (ψ : AddChar R ℂ) (A : Matrix m n R) (y : m → R) :
    AddChar (LinearMap.range A.mulVecLin) ℂ where
  toFun z := ψ (y ⬝ᵥ z.val)
  map_zero_eq_one' := by
    change ψ (y ⬝ᵥ (0 : m → R)) = 1
    rw [dotProduct_zero, ψ.map_zero_eq_one]
  map_add_eq_mul' z w := by
    change ψ (y ⬝ᵥ (z.val + w.val)) = _
    rw [dotProduct_add, ψ.map_add_eq_mul]

/-- Test on one column at a time, allowing every scalar multiplier.
Primitivity makes the resulting multiplicative shifts distinguish entries. -/
theorem detect (h : ψ.IsPrimitive) (A : Matrix m n R) {y z : m → R}
    (eq : pairing ψ A y = pairing ψ A z) : Aᵀ *ᵥ y = Aᵀ *ᵥ z := by
  classical
  rw [mulVec_transpose, mulVec_transpose]
  funext j
  apply AddChar.to_mulShift_inj_of_isPrimitive h
  apply AddChar.ext
  intro b
  let x : n → R := Pi.single j b
  have e := DFunLike.congr_fun eq ⟨A *ᵥ x, x, rfl⟩
  change ψ (y ⬝ᵥ A *ᵥ x) = ψ (z ⬝ᵥ A *ᵥ x) at e
  rw [dotProduct_mulVec, dotProduct_mulVec, dotProduct_single, dotProduct_single] at e
  exact e

variable [Finite R]

/-- Choose one preimage per point. Separation gives an injection into the dual,
whose order equals that of the finite additive group. -/
theorem transpose_le (h : ψ.IsPrimitive) (A : Matrix m n R) :
    Nat.card (Set.range Aᵀ.mulVec) ≤ Nat.card (Set.range A.mulVec) := by
  let V := LinearMap.range A.mulVecLin
  let _ := Fintype.ofFinite V
  choose y hy using fun x : Set.range Aᵀ.mulVec => x.property
  have inj : Function.Injective (fun x => pairing ψ A (y x)) := by
    intro x z eq
    exact Subtype.ext ((hy x).symm.trans ((detect h A eq).trans (hy z)))
  have bound := Nat.card_le_card_of_injective _ inj
  change Nat.card (Set.range Aᵀ.mulVec) ≤ Nat.card (AddChar V ℂ) at bound
  change _ ≤ Nat.card V
  rwa [Nat.card_eq_fintype_card (α := AddChar V ℂ), AddChar.card_eq,
    ← Nat.card_eq_fintype_card] at bound

theorem card_of_primitive (h : ψ.IsPrimitive) (A : Matrix m n R) :
    Nat.card (Set.range A.mulVec) = Nat.card (Set.range Aᵀ.mulVec) :=
  le_antisymm (by simpa only [transpose_transpose] using transpose_le h Aᵀ) (transpose_le h A)

end Quadratic.Level.Adjoint
