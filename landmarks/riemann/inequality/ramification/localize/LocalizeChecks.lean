import FrameSource
import LocalCost
import Lean.Util.CollectAxioms

namespace Inequality.Ramification.Localize
open Lean
open _root_.Inequality.Ramification.Symmetric

/-- A nonunitary frame can amplify even a single monomial. -/
theorem scalar_test (s : Sym (Fin 2) 2) :
    orbitEntry ((2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) s s = 4 := by
  rw [scale_orbit, identity_orbit, ite_eq_left rfl]
  norm_num

/-- A singular matrix cannot replace a frame for spanning. -/
theorem zero_test (s t : Sym (Fin 2) 2) :
    orbitEntry (0 : Matrix (Fin 2) (Fin 2) ℤ) s t = 0 := by
  simpa using scale_orbit (0 : ℤ) (1 : Matrix (Fin 2) (Fin 2) ℤ) s t

run_cmd do
  let mods := (← getEnv).header.moduleNames.filter fun n =>
    n.isAtomic && !([`Lean, `Mathlib, `Std, `Init, `Batteries].contains n)
  let (used, _, _) ← ShortChecks.follow ``shortSource false mods
  for n in [``frame_mul, ``frame_one, ``orbit_mul, ``words_mul, ``entry, ``read,
      ``vector_span, ``vector_height, ``height, ``mass_eq, ``column_bound, ``count_words,
      ``orbit_bound, ``generator_mem, ``coefficient_matrix, ``clear_frame, ``integral_value,
      ``Symmetric.arithmetic_size, ``Symmetric.arithmetic_embedding,
      ``Symmetric.conjugate_scale, ``Transported.joint_preimage] do
    unless used.contains n do throwError "Missing dependency {n}"
  for n in [``Symmetric.shortSource, ``Symmetric.from_representatives,
      ``Symmetric.generator_mem, ``Symmetric.allowance] do
    if used.contains n then throwError "Unexpected common denominator dependency {n}"
  for n in [``shortSource, ``frame_mul, ``mass_eq, ``generator_mem, ``scalar_test, ``zero_test] do
    let axs ← collectAxioms n
    unless axs.all #[``propext, ``Classical.choice, ``Quot.sound].contains do
      throwError "Unexpected axioms for {n}: {axs}"
  logInfo "Verified the integral frame basis and uniform height without a common denominator"

end Inequality.Ramification.Localize
