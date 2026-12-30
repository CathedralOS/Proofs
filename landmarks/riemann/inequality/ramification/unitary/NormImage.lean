import ReceiveIsometry
import Mathlib.LinearAlgebra.UnitaryGroup

noncomputable section
namespace Inequality.Ramification.Definite
open Matrix
open scoped Matrix

theorem norm_map {A B : Type*} [Monoid A] [Monoid B] [Star A] [Star B]
    (f : A →* B) (adjoint : ∀ x, f (star x) = star (f x))
    {x : A} (h : x * star x = 1) : f x * star (f x) = 1 :=
  Transported.norm_image A B (· * ·) star 1 (· * ·) star 1 f Eq Eq
    (fun _ _ _ => Eq.trans) (fun a _ _ => congrArg (a * ·))
    (fun _ _ => congrArg f) (fun a b => (map_mul f a b).symm)
    (fun a => (adjoint a).symm) (map_one f) x h

variable {A B : Type} [CommRing A] [CommRing B] [StarRing A] [StarRing B]
    {ι : Type} [Fintype ι] [DecidableEq ι]

def matrixMap (f : A →+* B) : Matrix ι ι A →* Matrix ι ι B where
  toFun X := X.map f
  map_one' := Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' _ _ := Matrix.map_mul

theorem unitaryMap (f : A →+* B) (hf : ∀ x, f (star x) = star (f x))
    (X : Matrix.unitaryGroup ι A) : X.val.map f ∈ Matrix.unitaryGroup ι B := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  exact norm_map (matrixMap f) (fun _ => Matrix.conjTranspose_map f hf) X.property.2

def changeRing (f : A →+* B) (hf : ∀ x, f (star x) = star (f x)) :
    Matrix.unitaryGroup ι A →* Matrix.unitaryGroup ι B where
  toFun X := ⟨_, unitaryMap f hf X⟩
  map_one' := Subtype.ext (matrixMap (ι := ι) f).map_one
  map_mul' X Y := Subtype.ext ((matrixMap f).map_mul X.val Y.val)

theorem changeRing_injective (f : A →+* B) (hf : ∀ x, f (star x) = star (f x))
    (inj : Function.Injective f) :
    Function.Injective (changeRing (ι := ι) f hf) := by
  intro X Y e
  exact Subtype.ext ((Matrix.map_injective inj) (congrArg Subtype.val e))

end Inequality.Ramification.Definite
end
