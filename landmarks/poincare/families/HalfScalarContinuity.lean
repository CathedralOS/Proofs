import WidthEvolution
import Mathlib.Topology.Order.Compact

namespace Poincare.Width.Observation
open Set
universe u

/-- Compactness is needed in space only. The time slab may be half-open. -/
theorem halfScalar_continuous {H : ℝ} (T : Observation.{u} H)
    (i : Fin (T.eventCount + 1)) (p : ConnectedComponents (T.stage i).Carrier)
    {F : ℝ → (T.stage i).Carrier → ℝ}
    (cont : ContinuousOn (fun q : ℝ × (T.stage i).Carrier => F q.1 q.2) (T.interval i ×ˢ univ)) :
    ContinuousOn (fun s => halfScalar (M := T.stage i) p (F s)) (T.interval i) := by
  have compact : IsCompact {x : (T.stage i).Carrier | ConnectedComponents.mk x = p} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe p
    change IsCompact ((ConnectedComponents.mk : (T.stage i).Carrier → _) ⁻¹' {ConnectedComponents.mk x})
    rw [connectedComponents_preimage_singleton]
    exact isClosed_connectedComponent.isCompact
  have family : Continuous (fun q : T.interval i × (T.stage i).Carrier => F q.1 q.2) := by
    exact cont.comp_continuous
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      (fun q => ⟨q.1.property, mem_univ _⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  exact (compact.continuous_sInf (f := fun s : T.interval i => F s) family).div_const 2

/-- Even for a half-open slab there is a closed window to the right
    of each point below the horizon, including the start of a slab. -/
theorem halfScalar_window {H : ℝ} (T : Observation.{u} H)
    (i : Fin (T.eventCount + 1)) (p : ConnectedComponents (T.stage i).Carrier)
    {F : ℝ → (T.stage i).Carrier → ℝ}
    (cont : ContinuousOn (fun q : ℝ × (T.stage i).Carrier => F q.1 q.2) (T.interval i ×ˢ univ))
    {t : ℝ} (ht : t ∈ T.interval i) (before : t < H) :
    ∃ b, t < b ∧ ContinuousOn (fun s => halfScalar (M := T.stage i) p (F s)) (Icc t b) := by
  obtain ⟨b, hb, sub⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (T.outgoing ht before)
  exact ⟨b, hb, (T.halfScalar_continuous i p cont).mono sub⟩

/-- info: 'Poincare.Width.Observation.halfScalar_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms halfScalar_window


open Lean in
run_cmd do
  let some window := (← getConstInfo ``halfScalar_window).value? (allowOpaque := true)
    | throwError "Missing proof of halfScalar_window"
  for dst in [``halfScalar_continuous, ``outgoing] do
    unless window.getUsedConstantsAsSet.contains dst do
      throwError "Proof of halfScalar_window no longer uses {dst}"
  let some body := (← getConstInfo ``halfScalar_continuous).value? (allowOpaque := true)
    | throwError "Missing proof of halfScalar_continuous"
  for dst in [``IsCompact.continuous_sInf, ``connectedComponents_preimage_singleton] do
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of halfScalar_continuous no longer uses {dst}"

end Poincare.Width.Observation
