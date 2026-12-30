import Ends

namespace Poincare.Leaf
open DifferentialGeometry.Topology Extinction Separation OneTube Set Relation
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

-- One vertex per capped component and one edge per tube, keeping its original index.
def Adj (x y : ConnectedComponents E.capped.Carrier) : Prop :=
  ∃ b s, x = vertex E b s ∧ y = vertex E b (!s)

theorem vertex_mem (a : E.tubes.Index) (s : Bool) :
    vertex E a s ∈ associated E (middle E a) :=
  ⟨E.tubes.coreBoundarySphere (a, s) midpoint.1,
    tube_component E a (midpoint.1, SphericalTubeSystem.boundaryLevel s), rfl⟩

theorem same_source {a b : E.tubes.Index} {s t : Bool} (eq : vertex E a s = vertex E b t) :
    middle E a = middle E b := by
  obtain ⟨p, _, ends⟩ := source_map E
  exact (ends a s).symm.trans ((congrArg p eq).trans (ends b t))

-- All components meeting the cut core are endpoints, even with several tubes.
theorem endpoints (a : E.tubes.Index) (K : ConnectedComponents E.capped.Carrier) :
    K ∈ associated E (middle E a) ↔
      ∃ b, middle E b = middle E a ∧ ∃ s, vertex E b s = K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨b, s, hs⟩ := touched E a x hx
    obtain ⟨p, base, ends⟩ := source_map E
    exact ⟨b, (ends b s).symm.trans ((congrArg p hs).trans ((base x).trans hx)), s, hs⟩
  · rintro ⟨b, hb, s, rfl⟩
    rw [← hb]
    exact vertex_mem E b s

-- A test on the capped components that agrees at both ends of every tube
-- descends to a continuous test on the source.
theorem descend (test : ConnectedComponents E.capped.Carrier → Bool)
    (same : ∀ b, test (vertex E b false) = test (vertex E b true)) :
    ∃ F : ConnectedComponents M.Carrier → Bool,
      ∀ K C, K ∈ associated E C → test K = F C := by
  let : DiscreteTopology (ConnectedComponents E.capped.Carrier) :=
    ConnectedComponents.discreteTopology_iff.mpr fun y => by
      rw [← E.capped.componentSet_mk]
      exact E.capped.isOpen_componentSet _
  let f : C(E.tubes.core, Bool) :=
    ⟨test ∘ ConnectedComponents.mk ∘ E.capping.coreInclusion,
      (continuous_of_discreteTopology (f := test)).comp
        (ConnectedComponents.continuous_coe.comp E.capping.coreInclusion.continuous)⟩
  let v : C(E.tubes.core, M.Carrier) := ⟨Subtype.val, continuous_subtype_val⟩
  let g : E.tubes.Index → C(Band, Bool) := fun b => ContinuousMap.const _ (test (vertex E b true))
  have agree (b : E.tubes.Index) (x : E.tubes.core) (z : Band) (hz : v x = band E b z) :
      f x = g b z := by
    obtain ⟨s, hs⟩ := seam E (a := b) (z := z) (hz ▸ (show v x ∈ E.tubes.core from x.property))
    have eq : x = E.tubes.coreBoundarySphere (b, s) z.val.1 := Subtype.ext (hz.trans (congrArg _ hs))
    rw [eq]
    refine (congrArg test (boundary_vertex E (b, s) z.val.1)).trans ?_
    cases s
    · exact same b
    · rfl
  have disj : Pairwise fun i j => Disjoint (range (band E i)) (range (band E j)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨u, rfl⟩ ⟨z, hz⟩
    exact Set.disjoint_left.mp (E.tubes.disjoint ne) (mem_range_self u.val) ⟨z.val, hz⟩
  let : CompactSpace E.tubes.core := isCompact_iff_compactSpace.mp E.capping.core_compact
  obtain ⟨F, core, _⟩ := glue v (band E) f g Subtype.val_injective
    (fun i => (E.tubes.smooth i).isEmbedding.injective.comp Subtype.val_injective) disj (cover E) agree
  refine ⟨F.continuous.connectedComponentsLift, ?_⟩
  rintro _ _ ⟨x, rfl, rfl⟩
  exact (core x).symm

theorem connected (C : ConnectedComponents M.Carrier) (V W : ConnectedComponents E.capped.Carrier)
    (v : V ∈ associated E C) (w : W ∈ associated E C) :
    ReflTransGen (Adj E) V W := by
  classical
  let test := fun K => decide (ReflTransGen (Adj E) V K)
  have same (b : E.tubes.Index) : test (vertex E b false) = test (vertex E b true) := by
    have iff : ReflTransGen (Adj E) V (vertex E b false) ↔ ReflTransGen (Adj E) V (vertex E b true) :=
      ⟨fun p => p.tail ⟨b, false, rfl, rfl⟩, fun p => p.tail ⟨b, true, rfl, rfl⟩⟩
    exact decide_eq_decide.mpr iff
  obtain ⟨F, ext⟩ := descend E test same
  have yes : test W = true :=
    (ext W C w).trans ((ext V C v).symm.trans (decide_eq_true ReflTransGen.refl))
  exact of_decide_eq_true yes

theorem associated_iff (a : E.tubes.Index) (K : ConnectedComponents E.capped.Carrier) :
    K ∈ associated E (middle E a) ↔ ReflTransGen (Adj E) (vertex E a false) K := by
  refine ⟨connected E _ _ K (vertex_mem E a false), ?_⟩
  intro path
  induction path with
  | refl => exact vertex_mem E a false
  | tail _ step ih =>
    obtain ⟨b, s, rfl, rfl⟩ := step
    obtain ⟨d, hd, t, he⟩ := (endpoints E a _).mp ih
    exact (endpoints E a _).mpr ⟨b, (same_source E he.symm).trans hd, !s, rfl⟩

end Poincare.Leaf
