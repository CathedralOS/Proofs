import Trace
import AlexanderCone

namespace Poincare.Cone
open DifferentialGeometry.Topology ConnectedSumQuotient Metric
open scoped Manifold ContDiff
universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace Model Y]

/-- An unparametrized exterior ball. Only the boundary as a set is marked. -/
def Exterior (d : BallChart 3 (𝓡 3) Y) : Prop :=
  ∃ H : d.Punctured ≃ₜ closedBall (0 : Model) 1,
    Set.range (fun z => (H (d.boundaryMap z) : Model)) = Metric.sphere (0 : Model) 1

/-- Correct the boundary by coning the inverse of both identification maps. -/
theorem marked (d : BallChart 3 (𝓡 3) Y) (a : Surface Model ≃ₜ Surface Model)
    (hd : Exterior d) :
    ∃ K : d.Punctured ≃ₜ closedBall (0 : Model) 1,
      ∀ z : Surface Model, (K (d.boundaryMap (a z)) : Model) = (z : Model) := by
  obtain ⟨H, image⟩ := hd
  let b (z : Surface Model) : Surface Model :=
    ⟨H (d.boundaryMap z), by unfold Surface; rw [← image]; exact ⟨z, rfl⟩⟩
  have inj : Function.Injective b := by
    intro x y he
    have e : (H (d.boundaryMap x) : Model) = (H (d.boundaryMap y) : Model) :=
      congrArg (fun z : Surface Model => z.val) he
    exact d.boundaryMap_injective (H.injective (Subtype.ext e))
  have surj : Function.Surjective b := by
    intro z
    obtain ⟨w, hw⟩ := show z.val ∈ Set.range (fun x => (H (d.boundaryMap x) : Model)) by
      rw [image]; exact z.property
    exact ⟨w, Subtype.ext hw⟩
  have cont : Continuous b := Continuous.subtype_mk
    (continuous_subtype_val.comp (H.continuous.comp d.continuous_boundaryMap)) _
  let B : Surface Model ≃ₜ Surface Model :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective b ⟨inj, surj⟩) cont
  let J := (a.trans B).symm
  let C : closedBall (0 : Model) 1 ≃ₜ closedBall (0 : Model) 1 :=
    (ambient J).subtype (fun x => by
      change x ∈ closedBall (0 : Model) 1 ↔ extend J x ∈ closedBall (0 : Model) 1
      rw [mem_closedBall, mem_closedBall, dist_zero_right, dist_zero_right, norm_extend])
  refine ⟨H.trans C, fun z => ?_⟩
  change extend J ((a.trans B) z : Model) = (z : Model)
  simpa [J] using ray J ((a.trans B) z) 1 zero_le_one

/-- Pastes two complementary pieces by the given attaching homeomorphism.
    No smoothness or orientation assumption enters this gluing. -/
theorem refill [T2Space X] [CompactSpace X] [CompactSpace Y]
    (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
    (a : Surface Model ≃ₜ Surface Model) (hd : Exterior d) :
    ∃ H : ConnectedSumQuotient c d a ≃ₜ X, ∀ p : c.Punctured, H (inl c d a p) = p.val := by
  obtain ⟨K, boundary⟩ := marked d a hd
  have source (q : d.Punctured) : (K q : Model) ∈ c.chart.source :=
    c.closedBall_subset_source (closedBall_subset_closedBall (by norm_num : (1 : ℝ) ≤ 2)
      (K q).property)
  let cap (q : d.Punctured) := c.chart (K q)
  have cont : Continuous cap := c.chart.contMDiffOn_toFun.continuousOn.comp_continuous
    (continuous_subtype_val.comp K.continuous) source
  have seam (z : Surface Model) : cap (d.boundaryMap (a z)) = (c.boundaryMap z : X) :=
    congrArg c.chart (boundary z)
  let pieces : c.Punctured ⊕ d.Punctured → X := Sum.elim Subtype.val cap
  have ok : ∀ x y, adjunctionRel c.boundaryMap (d.boundaryMap ∘ a) x y → pieces x = pieces y := by
    rintro _ _ ⟨z, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (seam z).symm
    exact seam z
  let glue : ConnectedSumQuotient c d a → X := Quot.lift pieces ok
  have continuous : Continuous glue := continuous_adjunction_lift _ _ ok
    (Continuous.sumElim continuous_subtype_val cont)
  have mixed (p : c.Punctured) (q : d.Punctured) (e : p.val = cap q) :
      inl c d a p = inr c d a q := by
    have unit : dist (K q : Model) 0 = 1 := le_antisymm (mem_closedBall.mp (K q).property)
      (le_of_not_gt fun lt => p.property ⟨_, mem_ball.mpr lt, e.symm⟩)
    let z : Surface Model := ⟨K q, mem_sphere.mpr unit⟩
    exact (inl_eq_inr_iff c d a p q).mpr
      ⟨z, Subtype.ext e.symm, K.injective (Subtype.ext (boundary z))⟩
  have inj : Function.Injective glue := by
    intro x y
    rcases jointly_surjective c d a x with ⟨p, rfl⟩ | ⟨q, rfl⟩ <;>
      rcases jointly_surjective c d a y with ⟨r, rfl⟩ | ⟨s, rfl⟩
    · exact fun e => congrArg (inl c d a) (Subtype.ext e)
    · exact mixed p s
    · exact fun e => (mixed r q e.symm).symm
    exact fun e => congrArg (inr c d a) (K.injective (Subtype.ext
      (c.chart.toPartialEquiv.injOn (source q) (source s) e)))
  have surj : Function.Surjective glue := by
    intro x
    by_cases hx : x ∈ c.chart '' ball (0 : Model) 1
    · obtain ⟨v, hv, rfl⟩ := hx
      obtain ⟨q, eq⟩ := K.surjective ⟨v, ball_subset_closedBall hv⟩
      exact ⟨inr c d a q, congrArg c.chart (congrArg Subtype.val eq)⟩
    exact ⟨inl c d a ⟨x, hx⟩, rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective glue ⟨inj, surj⟩)
    continuous, fun _ => rfl⟩

/-- info: 'Poincare.Cone.refill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms refill

end Poincare.Cone

namespace Poincare.Cone
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors
open Cylinder Flanks Radial Germ Reparametrize ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

def Round (X : Type u) [TopologicalSpace X] : Prop := Nonempty (X ≃ₜ Poincare.Sphere)

/-- A single marked ball on a topological sphere with a smooth atlas.
    No compatibility with the witness of roundness is assumed. -/
def Exteriors : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] [ChartedSpace Model Y] [IsManifold (𝓡 3) ∞ Y]
    [T2Space Y] (d : BallChart 3 (𝓡 3) Y), Round Y → Exterior d

def Known (F : Label.{u}) : Prop := Trivial F.Carrier → Round F.Carrier

def RecognizedStage (M : Stage.{u}) : Prop := ∀ C, Known (M.component C)

theorem transport {F G : Label.{u}} (D : F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Carrier)
    (h : Known G) : Known F := by
  intro t
  obtain ⟨s⟩ := h (carry D.toHomeomorph t)
  exact ⟨D.toHomeomorph.trans s⟩

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

/-- Only the exterior of the far summand must be filled.
    Its spherical witness need not be smooth. -/
theorem rejoin (exteriors : Exteriors.{u}) (x : State E) (e : End E)
    (hx : Prune.Good E x) (leaf : Active E x e)
    (solution : Solved E x e hx leaf Radial.unit Radial.unit)
    (near : Round (stage E (single E (node E e))))
    (far : Round (stage E (drop E x e))) : Round (stage E x) := by
  let _ := Patches.atlas E x hx
  let _ := Patches.atlas E (single E (node E e)) (singleton_good E _)
  let _ := Patches.atlas E (drop E x e) (preserved E x e hx leaf)
  let _ := Patches.smooth E (drop E x e) (preserved E x e hx leaf)
  obtain ⟨c, d, _, _, D, _, _⟩ := solution
  let _ := csChartedSpace c d (Interiors.turn E e.1 e.2).toHomeomorph
  obtain ⟨s⟩ := near
  obtain ⟨t⟩ := far
  let _ : CompactSpace (stage E (single E (node E e))) :=
    s.symm.surjective.compactSpace s.symm.continuous
  let _ : CompactSpace (stage E (drop E x e)) :=
    t.symm.surjective.compactSpace t.symm.continuous
  obtain ⟨H, _⟩ := refill c d (Interiors.turn E e.1 e.2).toHomeomorph (exteriors d ⟨t⟩)
  exact ⟨D.symm.toHomeomorph.trans (H.trans s)⟩

theorem capped (caps : RecognizedStage E.capped) (k : ConnectedComponents E.capped.Carrier)
    (simple : Stages.Simple (E.capped.component k).Carrier) :
    Round (stage E (single E k)) := by
  let _ := simple.simple
  let _ := Patches.atlas E (single E k) (singleton_good E k)
  obtain ⟨s⟩ := caps k (fun _ => inferInstance)
  obtain ⟨d, _⟩ := Interiors.terminal E k
  exact ⟨d.symm.toHomeomorph.trans s⟩

-- The combinatorial induction is the one in isotopy/Leaf.lean.
theorem reconstruct (exteriors : Exteriors.{u}) (caps : RecognizedStage E.capped)
    {x : State E} {n : ℕ} (run : Run E x n) :
    ∀ _hx : Prune.Good E x, Stages.Simple (stage E x) →
      (∀ y, Relation.ReflTransGen (Stages.Move E) x y →
        ∃ hy : Prune.Good E y, ∀ e (leaf : Active E y e),
          Solved E y e hy leaf Radial.unit Radial.unit) → Round (stage E x) := by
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
    refine rejoin E exteriors x e hx cut.active (all e cut.active)
      (capped E caps _ tip) (ih (preserved E x e hx cut.active) next ?_)
    exact fun y path => solutions y (path.head ⟨e, cut, rfl⟩)

theorem component (exteriors : Exteriors.{u}) (caps : RecognizedStage E.capped)
    (ready : ReadyToGlue E) (a : E.tubes.Index) :
    Known (M.component (middle E a)) := by
  intro h
  let hx := begin_good E a h
  let _ := Patches.atlas E (start E a) hx
  obtain ⟨run, all⟩ := ready a h
  obtain ⟨d, _⟩ := Interiors.initial E a h
  have simple := Stages.transport d.toHomeomorph (Stages.source (M := M) (middle E a) h)
  have round : Round (stage E (start E a)) := by
    apply reconstruct E exteriors caps run hx simple
    intro y path
    obtain ⟨_, hy, marks⟩ := all y path
    exact ⟨hy, fun e active => (marks e active).2⟩
  obtain ⟨s⟩ := round
  exact ⟨d.toHomeomorph.trans s⟩

theorem caps (ctrl : E.poincareControlled) (next : RecognizedStage Q) :
    RecognizedStage E.capped := by
  intro K
  rcases cap_component E K with ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
  · exact transport (F := E.capped.component K) (G := Q.component k) e (next k)
  apply transport (F := E.capped.component K) (G := E.discarded.component k) e
  intro t
  obtain ⟨D⟩ := discarded _ (ctrl k) t
  exact ⟨D.toHomeomorph⟩

theorem backward (exteriors : Exteriors.{u}) (ctrl : E.poincareControlled)
    (next : RecognizedStage Q) : RecognizedStage M := by
  obtain ⟨d, _, ready⟩ := Isotopy.along E
  let R := replace E d
  have recognized : RecognizedStage R.capped := caps E ctrl next
  intro C
  by_cases hit : Hit R C
  · obtain ⟨a, rfl⟩ := (hit_iff R C).mp hit
    exact component R exteriors recognized ready a
  obtain ⟨K, ⟨e⟩⟩ := uncut_component R C hit
  exact transport (F := M.component C) (G := R.capped.component K) e (recognized K)

theorem topological (exteriors : Exteriors.{u}) (traces : Isotopy.Controlled.{u})
    (smoothing : Smoothing.{u}) : Topological.{u} := by
  intro N _ _ _ _ _
  obtain ⟨C, hC⟩ := smoothing N
  let _ := C
  let _ : IsManifold (𝓡 3) ∞ N := hC
  obtain ⟨T, ⟨e⟩, ctrl, empty⟩ := traces N
  have stages : ∀ i, RecognizedStage (T.stage i) := by
    refine Fin.reverseInduction (motive := fun i => RecognizedStage (T.stage i)) ?_ ?_
    · intro C
      exact (ConnectedComponents.isEmpty_iff_isEmpty.mpr empty).elim C
    exact fun i ih => backward (T.transition i) exteriors (ctrl i) ih
  let _ : ConnectedSpace (T.stage 0).Carrier := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let k := ConnectedComponents.mk (e (Classical.arbitrary N))
  let d := e.trans ((T.stage 0).componentDiffeomorph k)
  obtain ⟨s⟩ := stages 0 k (carry d.toHomeomorph (fun _ => inferInstance))
  exact ⟨d.toHomeomorph.trans s⟩

open DifferentialGeometry.Topology.PiecewiseLinear in
theorem target (exteriors : Exteriors.{0}) (traces : Isotopy.Controlled.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_topological (topological exteriors traces
    (smoothing_of_PL (plApproximation_of_plApproximationManifold approximation) model))

/-- info: 'Poincare.Cone.target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms target

end Poincare.Cone

namespace Poincare.Cone
open Lean in
run_cmd do
  for (src, dst) in [
      (``target, ``topological), (``topological, ``backward),
      (``backward, ``Isotopy.along), (``backward, ``component),
      (``component, ``reconstruct), (``reconstruct, ``rejoin), (``reconstruct, ``Stages.step),
      (``rejoin, ``refill), (``refill, ``marked),
      (``marked, ``ambient), (``ambient, ``continuous_extend), (``ambient, ``inverse),
      (``inverse, ``Transported.retract_ray)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

run_cmd Poincare.Replay.paths ``target [`AlexanderCone, `ReceiveRays, `Trace,
  `Seam, `Leaf, `Collars, `Reparametrize, `Transition, `Germ, `Radial, `Flanks,
  `Cylinder, `Interiors, `Embedding, `Patches, `Stages, `Prune, `Recap, `Bridge,
  `Walk, `Height, `Winding, `CutsBase, `PoincareAtlas, `PoincareTransport]

end Poincare.Cone
