import Rebuild
import AffineCrease
import RestoreCrossing

open Lean

namespace Poincare.Crease.Pieces
open Set Topology Metric Filter Straighten
variable (P : Pieces) {p : OpenPartialHomeomorph Model Model}

/-- Specialize the saved no-fold proof. Openness supplies one positive
point and its companion, with no invariance requirement on the source. -/
theorem slopeOmega (h : P.Fits p) {z : Model} (hz : z ∈ p.source) (eq : P.L z = P.d) :
    0 < 1 + P.L P.v := by
  have line (w : Model) : ∀ᶠ t : ℝ in 𝓝[>] 0, z + t • w ∈ p.source := by
    have cv : Continuous (fun t : ℝ ↦ z + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have mem := cv.continuousAt (x := 0)
      (p.open_source.mem_nhds (by simpa using hz))
    exact nhdsWithin_le_nhds mem
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hx, hy⟩ := (pos.and
    ((line P.u).and (line (P.u + P.v)))).exists
  change 0 < t at ht
  let height := fun x : Model ↦ P.L x - P.d
  let move := fun x : Model ↦ fun s : ℝ ↦ x + s • P.v
  let x := z + t • P.u
  have high : height x = t := by
    dsimp [x, height]
    rw [map_add, eq, map_smul, P.normal, smul_eq_mul, mul_one, add_sub_cancel_left]
  have there : move x (height x) ∈ p.source := by
    rw [high]
    simpa only [move, x, smul_add, add_assoc] using hy
  apply lt_of_not_ge
  refine Crossing.noFold Model Model ℝ p (fun y ↦ P.b + P.A y) (fun y ↦ P.c + P.B y)
    (· ∈ p.source) Eq Eq height move (P.L P.v) 1 (· + ·) (· * ·) Eq (0 < ·) (· ≤ 0) False
    (fun _ _ _ ↦ Eq.trans) (fun _ _ ↦ Eq.symm) (fun _ _ e h ↦ e.symm ▸ h)
    ?_ ?_ (fun _ _ hs ↦ mul_nonpos_of_nonneg_of_nonpos hs.le)
    (fun _ hs ↦ hs.not_ge) (fun _ _ ↦ congrArg height) (fun _ _ h₁ h₂ ↦ p.injOn h₁ h₂)
    ?_ ?_ P.rank_one x hx there (show 0 < height x by rwa [high])
  · intro y s
    dsimp [height, move]
    rw [map_add, map_smul, smul_eq_mul]
    ring
  · intro s a
    rw [mul_add, mul_one]
  · intro y inSource positive
    exact (h y inSource).2 (sub_nonneg.mp positive.le)
  · intro y inSource negative
    exact (h y inSource).1 (sub_nonpos.mp negative)

-- The original slope and its callers are in FoldCoordinates and
-- AffineCrease. Walk their proof bodies, including private helpers.
private def dependencies (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let localModules := [none, env.getModuleIdxFor? ``slope, env.getModuleIdxFor? ``normalize,
    env.getModuleIdxFor? ``Crossing.noFold]
  let mut seen : NameSet := {}
  let mut queue := #[root]
  let mut i := 0
  while h : i < queue.size do
    let name := queue[i]
    i := i + 1
    if seen.contains name then continue
    seen := seen.insert name
    unless localModules.contains (env.getModuleIdxFor? name) do continue
    let some body := (← getConstInfo name).value? (allowOpaque := true) | continue
    for child in body.getUsedConstants do
      if [``slope, ``normalize, ``one_ball].contains child then
        throwError "used original proof {child}"
      queue := queue.push child
  return seen

run_meta do
  for (caller, original) in [(``normalize, ``slope), (``one_ball, ``normalize)] do
    let accepted ← try
      discard <| dependencies caller
      pure true
    catch e =>
      unless (← e.toMessageData.toString) == s!"used original proof {original}" do throw e
      pure false
    if accepted then throwError "accepted a substitution of {original}"
    IO.println s!"Refused {caller} via {original}"
  let normal := `Poincare.Crease.Pieces.normalizeOmega
  let ball := `Poincare.Crease.Pieces.oneBallOmega
  Rebuild.theoremWith ``normalize ``slope ``slopeOmega normal
  Rebuild.theoremWith ``one_ball ``normalize normal ball
  let seen ← dependencies ball
  for required in [normal, ``slopeOmega, ``rank_one, ``reciprocal, ``represent, ``flip_fits, ``Data.localized,
      ``Crossing.lowerImage, ``Crossing.collision, ``Crossing.noFold] do
    unless seen.contains required do throwError "missing proof dependency {required}"
  for name in [``slopeOmega, normal, ball] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms {axioms}"
    IO.println s!"Verified {name}"

end Poincare.Crease.Pieces
