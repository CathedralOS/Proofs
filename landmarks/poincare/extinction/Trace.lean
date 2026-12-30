namespace Poincare.Extinction
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

-- Componentwise, only the implication π₁ = 1 → sphere is needed.
def Trivial (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ x : X, Subsingleton (FundamentalGroup X x)

theorem carry {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : Trivial X) : Trivial Y := by
  intro y
  let := h (e.symm y)
  exact (fundamentalGroupMulEquivOfHomotopyEquiv e.symm.toHomotopyEquiv y (e.symm y) rfl).subsingleton

theorem detect {X : Type u} [TopologicalSpace X] (h : Trivial X) : Detected X Unit := by
  intro x
  let := h x
  exact ⟨1, fun _ _ _ => Subsingleton.elim _ _⟩

theorem no_handle : ¬ Trivial SphereTwoTimesCircle :=
  fun h => not_product (detect h) (Homeomorph.refl _)

def Recognized (F : Label.{u}) : Prop :=
  Trivial F.Carrier → HasSphereDiffeomorph (forget F)

theorem recognize_sum (F : Label.{u}) (L : List Label.{u})
    (e : F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (finiteConnectedSum L).Carrier)
    (factors : ∀ a ∈ L, Recognized a) : Recognized F := by
  intro h
  have laws := Atlas.canonical.{u}.laws Transport.transport Transport.unit
  have vk := Atlas.canonical.sums.finite_of_binary Atlas.canonical.binary laws
  have d : F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Atlas.canonical.sums.total L).Carrier := by
    rw [Atlas.total_eq]
    exact e
  let y := d (Classical.arbitrary F.Carrier)
  have sub := carry d.toHomeomorph h y
  have all : ∀ a ∈ L, HasSphereDiffeomorph (forget a) := by
    intro a ha
    apply factors a ha
    obtain ⟨i, rfl⟩ := List.get_of_mem ha
    intro x
    obtain ⟨φ, inj⟩ := Atlas.canonical.sums.summand vk L y i x
    exact ⟨fun p q => inj (sub.elim _ _)⟩
  obtain ⟨s⟩ := Atlas.canonical.sums.sphere_total laws L all
  exact ⟨d.trans s⟩

theorem discarded (F : Label.{u}) (h : isPoincareStandard F.Carrier) : Recognized F := by
  obtain ⟨P⟩ := h
  exact recognize_sum F P.factors P.diffeomorph fun a ha t =>
    recognize (standard_factor a (P.standard a ha)) (detect t)

theorem transfer {F G : Label.{u}} (e : F.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ G.Carrier)
    (h : Recognized G) : Recognized F := by
  intro t
  obtain ⟨s⟩ := h (carry e.toHomeomorph t)
  exact ⟨e.trans s⟩

-- Local geometric input for one cut. No relation between different sums is required.
def Step {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) : Prop :=
  ∀ C : ConnectedComponents M.Carrier,
    ∃ (caps : List (ConnectedComponents E.capped.Carrier)) (handles : List Label.{u}),
      (∀ a ∈ handles, Nonempty (a.Carrier ≃ₜ SphereTwoTimesCircle)) ∧
      Nonempty ((M.component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯
        (finiteConnectedSum (caps.map E.capped.component ++ handles)).Carrier)

def Good (M : Stage.{u}) : Prop := ∀ C, Recognized (M.component C)

theorem backward {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (split : Step E) (ctrl : E.poincareControlled) (next : Good Q) : Good M := by
  intro C
  obtain ⟨caps, handles, product, ⟨d⟩⟩ := split C
  refine recognize_sum _ _ d ?_
  intro a ha
  rcases List.mem_append.mp ha with hcap | hhandle
  · obtain ⟨K, _, rfl⟩ := List.mem_map.mp hcap
    rcases cap_component E K with ⟨k, ⟨e⟩⟩ | ⟨k, ⟨e⟩⟩
    · exact transfer (F := E.capped.component K) (G := Q.component k) e (next k)
    · exact transfer (F := E.capped.component K) (G := E.discarded.component k) e
        (discarded _ (ctrl k))
  · exact fun t => (no_handle (carry (product a hhandle).some t)).elim

theorem stages (T : FiniteCutCapTrace.{u}) (ctrl : T.poincareControlled) (empty : T.extinct)
    (split : ∀ i, Step (T.transition i)) : ∀ i, Good (T.stage i) := by
  refine Fin.reverseInduction (motive := fun i => Good (T.stage i)) ?_ ?_
  · intro C
    exact (ConnectedComponents.isEmpty_iff_isEmpty.mpr empty).elim C
  · exact fun i ih => backward (T.transition i) (split i) (ctrl i) ih

def Histories : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    ∃ T : FiniteCutCapTrace.{u}, Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ (T.stage 0).Carrier) ∧
      T.poincareControlled ∧ T.extinct ∧ ∀ i, Step (T.transition i)

theorem smooth (histories : Histories.{u}) : Smooth.{u} := by
  intro M _ _ _ _ _ _ _
  obtain ⟨T, ⟨e⟩, ctrl, empty, split⟩ := histories M
  let : ConnectedSpace (T.stage 0).Carrier := e.toHomeomorph.connectedSpace_iff.mp inferInstance
  let C := ConnectedComponents.mk (e (Classical.arbitrary M))
  let d := e.trans ((T.stage 0).componentDiffeomorph C)
  obtain ⟨s⟩ := stages T ctrl empty split 0 C (carry d.toHomeomorph (fun _ => inferInstance))
  exact ⟨d.trans s⟩

end Poincare.Extinction

namespace Poincare
open DifferentialGeometry.Topology.PiecewiseLinear

theorem from_extinction (histories : Extinction.Histories.{0})
    (approximation : PLApproximationManifold.{0} 3) (model : PLSmoothingModelCompact.{0} 3) :
    Problem.Target :=
  from_PLManifold approximation model (Extinction.smooth histories)

#print axioms Extinction.cap_component
#print axioms Extinction.no_handle
#print axioms Extinction.recognize_sum
#print axioms Extinction.stages
#print axioms Extinction.smooth
#print axioms from_extinction

end Poincare

open Lean Poincare Poincare.Extinction in
run_cmd do
  for (src, dst) in [(``from_extinction, ``Extinction.smooth), (``from_extinction, ``from_PLManifold),
      (``Extinction.smooth, ``stages), (``stages, ``backward), (``stages, ``Fin.reverseInduction),
      (``backward, ``cap_component), (``cap_component, ``retract_component),
      (``backward, ``discarded), (``backward, ``no_handle), (``backward, ``recognize_sum),
      (``discarded, ``standard_factor), (``no_handle, ``not_product),
      (``recognize_sum, ``Sums.summand), (``recognize_sum, ``Sums.sphere_total),
      (``recognize_sum, ``Transport.unit), (``recognize_sum, ``Transport.transport)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"
