import CheckLocal
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic

-- @images

-- @frames

namespace HelperChecks
open Lean Matrix Inequality.Ramification
open scoped Matrix

-- State both targets without the application-specific abbreviations.
theorem count {R ι : Type} [CommRing R] [Finite R] [Fintype ι]
    {F G : Matrix ι ι R} (h : F * G = 0)
    (size : Nat.card (Set.range F.mulVec) = Nat.card (Set.range G.mulVec)) :
    Nat.card (Set.range F.mulVec) ^ 2 ≤ Nat.card R ^ Fintype.card ι :=
  Images.square_le h size

theorem unitary {K : Type} [Field K] [StarRing K] {ι : Type} [Fintype ι] [DecidableEq ι]
    (X Y : (Matrix ι ι K)ˣ) (eq : X.valᴴ * X.val = Y.valᴴ * Y.val) :
    X.val * (Y⁻¹).val ∈ Matrix.unitaryGroup ι K :=
  Frames.compare X Y eq

-- An additive map need not kill the second image. Two identity maps on
-- the two-element group violate the resulting product bound.
theorem failure :
    Nat.card (ZMod 2) < Nat.card (Set.range (id : ZMod 2 → ZMod 2)) *
      Nat.card (Set.range (id : ZMod 2 → ZMod 2)) := by
  simp [Nat.card_eq_fintype_card, ZMod.card]

run_meta do
  for (actual, target) in [(``Images.square_le, ``count), (``Frames.compare, ``unitary)] do
    unless ← Meta.isDefEq (← getConstInfo actual).type (← getConstInfo target).type do
      throwError "changed concrete theorem {actual}"
  for (caller, step) in [(``Images.square_le, ``Images.product_le),
      (``Images.product_le, ``Transported.recover_image), (``Transported.recover_image, ``Transported.observe),
      (``Frames.compare, ``Transported.replace_frame), (``Transported.replace_frame, ``Transported.gram_right)] do
    let some body := (← getConstInfo caller).value? (allowOpaque := true) | throwError "missing proof"
    unless body.getUsedConstantsAsSet.contains step do throwError "{caller} bypassed {step}"
  for name in [``count, ``unitary, ``failure] do
    let axioms ← collectAxioms name
    unless axioms.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "unexpected axiom in {name}"
    IO.println s!"verified {name} with {axioms}"

end HelperChecks
