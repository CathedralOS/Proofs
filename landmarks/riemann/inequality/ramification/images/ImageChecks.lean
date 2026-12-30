import Collision
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Images
open Lean

/-- The product bound fails if the second image is not killed. -/
theorem nonzero_product :
    Nat.card (ZMod 2) < Nat.card (Set.range (id : ZMod 2 → ZMod 2)) *
      Nat.card (Set.range (id : ZMod 2 → ZMod 2)) := by
  simp [Nat.card_eq_fintype_card, ZMod.card]

run_cmd do
  let modules := #[`ImageBound, `ClearedImage, `ReceiveCancel, `AdjointStar, `AdjointIndex]
  let (used, _, _) ← ShortChecks.follow ``small_image false modules
  for name in [``Transported.observe, ``Transported.recover_image] do
    unless used.contains name && (← collectAxioms name).isEmpty do
      throwError "Unused or axiomatic Omega proof {name}"
  for name in [``product_le, ``square_le, ``reduced_mul, ``reduced_adjoint,
      ``Quadratic.Level.Adjoint.card_conjugate_transpose, ``Quadratic.Level.Adjoint.card_transpose] do
    unless used.contains name do throwError "Missing dependency on {name}"
  for name in [``small_image, ``collision, ``nonzero_product] do
    let axs ← collectAxioms name
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {name}: {axs}"
  logInfo "Verified image size, both Omega dependencies and integral division"

end Inequality.Ramification.Images
