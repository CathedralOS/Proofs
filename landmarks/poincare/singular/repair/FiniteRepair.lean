import Rebuild
import SingularChart
import RestoreRepair

open Lean

namespace Poincare.Singular
open Set Topology Metric Straighten
open scoped ContDiff Manifold Classical

private abbrev Map := OpenPartialHomeomorph Model Model

private def Ready (U D : Set Model) (p : Map) (s : Finset Model) : Prop :=
  (∀ z ∈ s, z ∈ U ∩ p.source) ∧ (∀ z ∈ s, Nonempty (Chart p z)) ∧
    ∀ x ∈ D, x ∉ s → Regular p x

private def Repaired (U : Set Model) (q p : Map) (z : Model) (s : Finset Model) (b : ℝ) : Prop :=
  q.source = p.source ∧ (∀ x ∉ U \ (s : Set Model), q =ᶠ[𝓝 x] p) ∧
    (∀ x, dist (q x) (p x) < b) ∧ ∀ x, x = z ∨ Regular p x → Regular q x

private def Done (U D : Set Model) (p : Map) (ε : ℝ) : Prop :=
  ∃ t : Map, t.source = p.source ∧ EqOn t p Uᶜ ∧
    (∀ x, dist (t x) (p x) < ε) ∧ ∀ x ∈ D, Regular t x

variable {U D : Set Model}

private theorem transfer (p q : Map) (z : Model) (s : Finset Model) (b : ℝ)
    (initial : Ready U D p (insert z s)) (first : Repaired U q p z s b) :
    Ready U D q s := by
  classical
  obtain ⟨hs, charts, old⟩ := initial
  obtain ⟨hq, fixed, _, good⟩ := first
  refine ⟨?_, ?_, ?_⟩
  · exact Repair.carry Model (Finset Model) Map insert (· ∈ ·)
      (fun _ _ _ => Finset.mem_insert_of_mem)
      (fun f x => x ∈ U ∩ f.source) (fun _ => q.source = p.source) p q z s
      (fun _ h eq => eq.symm ▸ h) (fun _ _ => hq) hs
  · exact Repair.carry Model (Finset Model) Map insert (· ∈ ·)
      (fun _ _ _ => Finset.mem_insert_of_mem)
      (fun f x => Nonempty (Chart f x)) (fun x => q =ᶠ[𝓝 x] p) p q z s
      (fun _ ⟨a⟩ eq => ⟨a.congr eq⟩) (fun x hx => fixed x (fun h => h.2 hx)) charts
  · exact Repair.regularAfter Model (Finset Model) Map insert (· ∉ ·) (· = ·) (· ≠ ·)
      (fun x z _ yes no => if h : x = z then yes h else no h)
      (fun _ _ _ neq out h => (Finset.mem_insert.mp h).elim neq out)
      (· ∈ D) (fun f x => Regular f x) p q z s old
      (fun x h => good x (.inl h)) (fun x h => good x (.inr h))

private theorem compose (p q : Map) (z : Model) (s : Finset Model) (ε : ℝ)
    (first : Repaired U q p z s (ε / 2)) (tail : Done U D q (ε / 2)) :
    Done U D p ε := by
  obtain ⟨hq, fixed, close, _⟩ := first
  obtain ⟨t, ht, unchanged, small, reg⟩ := tail
  refine ⟨t, ht.trans hq, ?_, ?_, reg⟩
  · exact fun x hx => (unchanged hx).trans (fixed x (fun h => hx h.1)).self_of_nhds
  · exact Repair.displacement Model Map ℝ (fun f g x => dist (f x) (g x))
      (· / 2) (· + ·) (· ≤ ·) (· < ·) (fun _ _ _ _ => dist_triangle _ _ _)
      (fun _ _ e h₁ h₂ => (add_lt_add h₁ h₂).trans_eq (add_halves e))
      (fun _ _ _ => lt_of_le_of_lt) p q t ε close small

private theorem single (ho : IsOpen U) (z : Model) (s : Finset Model) (hz : z ∉ s)
    (p : Map) (initial : Ready U D p (insert z s)) (b : ℝ) (hb : 0 < b)
    (G : Prop) (use : ∀ q, Repaired U q p z s b → G) : G := by
  obtain ⟨hu, hsrc⟩ := initial.1 z (Finset.mem_insert_self _ _)
  obtain ⟨a⟩ := initial.2.1 z (Finset.mem_insert_self _ _)
  have hv : U \ (s : Set Model) ∈ 𝓝 z :=
    (ho.sdiff s.finite_toSet.isClosed).mem_nhds ⟨hu, hz⟩
  obtain ⟨q, proof⟩ := a.repair hsrc hv b hb
  exact use q proof

/-- Finite repair via the restored Omega induction and the one-point construction. -/
theorem finiteOmega {p : OpenPartialHomeomorph Model Model} {U D : Set Model} (ho : IsOpen U)
    (s : Finset Model) (hs : ∀ z ∈ s, z ∈ U ∩ p.source)
    (charts : ∀ z ∈ s, Nonempty (Chart p z))
    (old : ∀ x ∈ D, x ∉ s → Regular p x) (ε : ℝ) (he : 0 < ε) :
    ∃ t : OpenPartialHomeomorph Model Model, t.source = p.source ∧
      EqOn t p Uᶜ ∧ (∀ x, dist (t x) (p x) < ε) ∧ ∀ x ∈ D, Regular t x := by
  classical
  refine Repair.finite Model (Finset Model) Map ℝ ∅ insert (· ∉ ·) (· / 2) (0 < ·)
    (Ready U D) (Done U D) (Repaired U) (fun _ => half_pos)
    transfer compose (single ho) ?_ ?_ s p ⟨hs, charts, old⟩ ε he
  · intro f ready b hb
    exact ⟨f, rfl, fun _ _ => rfl, fun x => by rw [dist_self]; exact hb,
      fun x hx => ready.2.2 x hx (Finset.notMem_empty _)⟩
  · intro P Q base step target
    exact Finset.induction_on (motive := fun t => ∀ f, P f t → ∀ b, 0 < b → Q f b)
      target base step

-- Follow proof bodies, including private helpers. Only the current module,
-- SingularChart and the restored block can depend on the old finite proof.
private def dependencies (root : Name) : CoreM NameSet := do
  let env ← getEnv
  let localModules := [none, env.getModuleIdxFor? ``finite, env.getModuleIdxFor? ``Repair.finite]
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
      if [``finite, ``one_ball, ``example_repaired].contains child then
        throwError "used original proof {child}"
      queue := queue.push child
  return seen

run_meta do
  -- The unmodified caller has the required statement but uses finite.
  let accepted ← try
    discard <| dependencies ``one_ball
    pure true
  catch e =>
    unless (← e.toMessageData.toString) == "used original proof Poincare.Singular.finite" do throw e
    pure false
  if accepted then throwError "accepted a substitution of finite"
  let ball := `Poincare.Singular.oneBallOmega
  let exampleName := `Poincare.Singular.exampleOmega
  Rebuild.theoremWith ``one_ball ``finite ``finiteOmega ball
  Rebuild.theoremWith ``example_repaired ``one_ball ball exampleName
  let seen ← dependencies exampleName
  for required in [ball, ``finiteOmega, ``transfer, ``compose, ``single, ``Finset.induction_on,
      ``Chart.congr, ``Chart.repair, ``Repair.finite, ``Repair.insertStep, ``Repair.continueWith,
      ``Repair.carry, ``Repair.regularAfter, ``Repair.other, ``Repair.displacement] do
    unless seen.contains required do throwError "missing proof dependency {required}"
  for name in [``finiteOmega, ball, exampleName] do
    let axioms ← collectAxioms name
    unless axioms == #[`propext, `Classical.choice, `Quot.sound] do
      throwError "unexpected axioms {axioms}"
    IO.println s!"Verified {name}"

end Poincare.Singular
