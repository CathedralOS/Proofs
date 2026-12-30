import ConePatch

namespace Poincare.PatchRecognition
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors
open Cylinder Flanks Radial Germ Reparametrize ConnectedSumQuotient Cone
open scoped Manifold ContDiff Topology
universe u

def KnownPatch (F : Label.{u}) : Prop := Trivial F.Carrier → Patched F.Carrier

def PatchesAt (M : Stage.{u}) : Prop := ∀ C, KnownPatch (M.component C)

theorem carryPatch {F G : Label.{u}} (D : F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Carrier)
    (h : KnownPatch G) : KnownPatch F := fun t =>
  (h (carry D.toHomeomorph t)).pullback D

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

def AtStage (x : State E) (hx : Prune.Good E x) : Prop :=
  let _ := Patches.atlas E x hx
  Patched (stage E x)

theorem rejoin (x : State E) (e : End E)
    (hx : Prune.Good E x) (leaf : Active E x e)
    (solution : Solved E x e hx leaf Radial.unit Radial.unit)
    (near : AtStage E (single E (node E e)) (singleton_good E _))
    (far : AtStage E (drop E x e) (preserved E x e hx leaf)) : AtStage E x hx := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  let _ := Patches.smooth E (single E (node E e)) (singleton_good E _)
  let _ := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  obtain ⟨c, d, _, _, D, _, _⟩ := solution
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  exact (patched_sum c d (Interiors.turn E e.1 e.2) near far).pullback D.symm

theorem capped (caps : PatchesAt E.capped) (k : ConnectedComponents E.capped.Carrier)
    (simple : Stages.Simple (E.capped.component k).Carrier) :
    AtStage E (single E k) (singleton_good E k) := by
  let _ := simple.simple
  let _ := Patches.atlas E (single E k) (singleton_good E k)
  obtain ⟨d, _⟩ := Interiors.terminal E k
  exact (caps k (fun _ => inferInstance)).pullback d.symm

-- The same pruning induction as isotopy/Leaf.lean, retaining a regular patch.
theorem reconstruct (caps : PatchesAt E.capped)
    {x : State E} {n : ℕ} (run : Run E x n) :
    ∀ hx : Prune.Good E x, Stages.Simple (stage E x) →
      (∀ y, Relation.ReflTransGen (Stages.Move E) x y →
        ∃ hy : Prune.Good E y, ∀ e (leaf : Active E y e),
          Solved E y e hy leaf Radial.unit Radial.unit) → AtStage E x hx := by
  induction run with
  | finish x empty k one last =>
    intro hx simple _
    have eq : x = single E k := Prod.ext empty one
    subst x
    exact capped E caps k (Stages.transport last.some simple)
  | step x e n cut tail ih =>
    intro hx simple solutions
    obtain ⟨next, tip⟩ := Stages.step E cut simple
    obtain ⟨_, all⟩ := solutions x .refl
    refine rejoin E x e hx cut.active (all e cut.active)
      (capped E caps _ tip) (ih (preserved E x e hx cut.active) next ?_)
    exact fun y path => solutions y (path.head ⟨e, cut, rfl⟩)

theorem component (caps : PatchesAt E.capped)
    (ready : ReadyToGlue E) (a : E.tubes.Index) :
    KnownPatch (M.component (middle E a)) := by
  intro h
  let hx := begin_good E a h
  let _ := Patches.atlas E (start E a) hx
  obtain ⟨run, all⟩ := ready a h
  obtain ⟨d, _⟩ := Interiors.initial E a h
  have simple := Stages.transport d.toHomeomorph (Stages.source (M := M) (middle E a) h)
  have round : AtStage E (start E a) hx := by
    apply reconstruct E caps run hx simple
    intro y path
    obtain ⟨_, hy, marks⟩ := all y path
    exact ⟨hy, fun e active => (marks e active).2⟩
  exact Patched.pullback round d

theorem caps (ctrl : E.poincareControlled) (next : PatchesAt Q) :
    PatchesAt E.capped := by
  intro K
  rcases cap_component E K with ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
  · exact carryPatch (F := E.capped.component K) (G := Q.component k) e (next k)
  apply carryPatch (F := E.capped.component K) (G := E.discarded.component k) e
  intro t
  obtain ⟨D⟩ := discarded _ (ctrl k) t
  exact Patched.ofDiffeomorph D

theorem backward (ctrl : E.poincareControlled)
    (next : PatchesAt Q) : PatchesAt M := by
  obtain ⟨d, _, ready⟩ := Isotopy.along E
  let R := replace E d
  have recognized : PatchesAt R.capped := caps E ctrl next
  intro C
  by_cases hit : Hit R C
  · obtain ⟨a, rfl⟩ := (hit_iff R C).mp hit
    exact component R recognized ready a
  obtain ⟨K, ⟨e⟩⟩ := uncut_component R C hit
  exact carryPatch (F := M.component C) (G := R.capped.component K) e (recognized K)

theorem topological (traces : Isotopy.Controlled.{u})
    (smoothing : Smoothing.{u}) : Topological.{u} := by
  intro N _ _ _ _ _
  obtain ⟨C, hC⟩ := smoothing N
  let _ := C
  let _ : IsManifold (𝓡 3) ∞ N := hC
  obtain ⟨T, ⟨e⟩, ctrl, empty⟩ := traces N
  have stages : ∀ i, PatchesAt (T.stage i) := by
    refine Fin.reverseInduction (motive := fun i => PatchesAt (T.stage i)) ?_ ?_
    · intro C
      exact (ConnectedComponents.isEmpty_iff_isEmpty.mpr empty).elim C
    exact fun i ih => backward (T.transition i) (ctrl i) ih
  let _ : ConnectedSpace (T.stage 0).Carrier := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let k := ConnectedComponents.mk (e (Classical.arbitrary N))
  let d := e.trans ((T.stage 0).componentDiffeomorph k)
  obtain ⟨s, _, _⟩ := stages 0 k (carry d.toHomeomorph (fun _ => inferInstance))
  exact ⟨d.toHomeomorph.trans s⟩

open DifferentialGeometry.Topology.PiecewiseLinear in
theorem target (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_topological (topological traces
    (smoothing_of_PL (plApproximation_of_plApproximationManifold approximation) model))

/-- info: 'Poincare.PatchRecognition.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

open Lean in
run_cmd do
  for (src, dst) in [
      (``target, ``topological), (``topological, ``backward), (``backward, ``Isotopy.along),
      (``backward, ``component), (``component, ``reconstruct), (``reconstruct, ``Stages.step),
      (``reconstruct, ``rejoin), (``rejoin, ``patched_sum), (``patched_sum, ``refill),
      (``patched_sum, ``Binary.normalize), (``patched_sum, ``Patched.exterior),
      (``patched_sum, ``Binary.cancel), (``patched_sum, ``Patched.atPoint),
      (``patched_sum, ``leftDefault_mem_interior), (``patched_sum, ``isLocalDiffeomorphAt_subtype_val),
      (``Patched.exterior, ``Patched.place), (``Patched.place, ``Patched.atPoint),
      (``Patched.place, ``ballChartTransport_scale), (``refill, ``marked),
      (``marked, ``ambient), (``ambient, ``continuous_extend), (``ambient, ``inverse),
      (``inverse, ``Transported.retract_ray)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

run_cmd Poincare.Replay.paths ``target [
  `ConePatch, `ConePlacement, `ConeTransition, `Normalize, `AlexanderCone, `ReceiveRays, `Trace,
  `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
  `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
  `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare.PatchRecognition
