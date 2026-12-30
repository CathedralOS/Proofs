import Puncture

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index)

abbrev Parts := Pieces E a ⊕ Band

-- This relation involves only the punctures, the cap parametrizations and
-- the cylinder. No quotient map into the source occurs in its definition.
def Along (p : Pieces E a) (z : Band) : Prop :=
  z = rim p.1 z.val.1 ∧ p.2.val = attached E a p.1 z.val.1

def Join : Parts E a → Parts E a → Prop
  | .inl p, .inl q => p = q
  | .inr z, .inr w => z = w
  | .inl p, .inr z => Along E a p z
  | .inr z, .inl p => Along E a p z

theorem mixed (inj : Function.Injective (vertex E a))
    (r : C(Pieces E a, E.tubes.core))
    (spec : ∀ p, E.capping.coreInclusion (r p) = p.2.val) (p : Pieces E a) (z : Band) :
    (r p).val = band E a z ↔ Along E a p z := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  constructor
  · intro eq
    have mem : band E a z ∈ E.tubes.core := eq ▸ (r p).property
    obtain ⟨s, hs⟩ := seam E mem
    have core : r p = E.tubes.coreBoundarySphere (a, s) z.val.1 :=
      Subtype.ext (eq.trans (congrArg (band E a) hs))
    have same := (spec p).symm.trans (congrArg E.capping.coreInclusion core)
    have label : ConnectedComponents.mk p.2.val = vertex E a p.1 := p.2.property.1
    have side : p.1 = s := inj (label.symm.trans
      ((congrArg ConnectedComponents.mk same).trans (boundary_vertex E _ _)))
    subst s
    exact ⟨hs, same.trans (attached_eq E a p.1 z.val.1).symm⟩
  · rintro ⟨hz, hp⟩
    have core : r p = E.tubes.coreBoundarySphere (a, p.1) z.val.1 :=
      E.capping.core_embedding.isEmbedding.injective
        ((spec p).trans (hp.trans (attached_eq E a p.1 z.val.1)))
    exact (congrArg Subtype.val core).trans (congrArg (band E a) hz.symm)

theorem quotient_map (single : Single E a) (inj : Function.Injective (vertex E a)) :
    ∃ f : C(Parts E a, (M.component (middle E a)).Carrier),
      Topology.IsQuotientMap f ∧ ∀ u v, f u = f v ↔ Join E a u v := by
  obtain ⟨r, hr, spec, restore_iff⟩ := restore E a single inj
  let q : C(Parts E a, M.Carrier) := ⟨Sum.elim (Subtype.val ∘ r) (band E a),
    (continuous_subtype_val.comp r.continuous).sumElim (band E a).continuous⟩
  have mem (d) : ConnectedComponents.mk (q d) = middle E a := by
    cases d with
    | inl p => exact (restore_iff _).mpr (mem_range_self p)
    | inr z => exact tube_component E a z.val
  let f : C(Parts E a, (M.component (middle E a)).Carrier) :=
    ⟨fun d => ⟨q d, mem d⟩, q.continuous.subtype_mk mem⟩
  have onto : Function.Surjective f := by
    intro x
    have hx : ConnectedComponents.mk x.val = middle E a := x.property
    rcases cover E x.val with ⟨u, hu⟩ | ⟨b, z, hz⟩
    · obtain ⟨p, hp⟩ := (restore_iff u).mp ((congrArg ConnectedComponents.mk hu).trans hx)
      exact ⟨.inl p, Subtype.ext ((congrArg Subtype.val hp).trans hu)⟩
    · have eq := single b ((tube_component E b z.val).symm.trans
        ((congrArg ConnectedComponents.mk hz).trans hx))
      subst b
      exact ⟨.inr z, Subtype.ext hz⟩
  let : ∀ s, CompactSpace (puncture E a s) := puncture_compact E a single inj
  refine ⟨f, f.continuous.isClosedMap.isQuotientMap f.continuous onto, ?_⟩
  rintro (p | z) (q' | w)
  · exact ⟨fun h => hr (Subtype.ext (congrArg (fun y : (M.component (middle E a)).Carrier => y.val) h)),
      fun h => congrArg (fun v => f (.inl v)) h⟩
  · exact ⟨fun h => (mixed E a inj r spec p w).mp (congrArg Subtype.val h),
      fun h => Subtype.ext ((mixed E a inj r spec p w).mpr h)⟩
  · exact ⟨fun h => (mixed E a inj r spec q' z).mp (congrArg Subtype.val h.symm),
      fun h => Subtype.ext ((mixed E a inj r spec q' z).mpr h).symm⟩
  · exact ⟨fun h => Subtype.ext ((E.tubes.smooth a).isEmbedding.injective (congrArg Subtype.val h)),
      fun h => congrArg (fun v => f (.inr v)) h⟩

theorem presentation (single : Single E a) (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ R : Setoid (Parts E a), (∀ u v, R.r u v ↔ Join E a u v) ∧
      Nonempty (Quotient R ≃ₜ (M.component (middle E a)).Carrier) := by
  obtain ⟨f, quotient, ker⟩ := quotient_map E a single (ends_injective E a h)
  exact ⟨Setoid.ker f, ker, ⟨quotient.homeomorph⟩⟩

/-- info: 'Poincare.OneTube.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms presentation
end Poincare.OneTube

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation
universe u

-- The release defines an adjunction by the generating identifications,
-- while a quotient map exposes its full kernel.
theorem realize {A B X Y : Type*} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Y]
    (i : A → B) (j : A → X) (f : C(B ⊕ X, Y)) (quot : Topology.IsQuotientMap f)
    (seams : ∀ a, f (.inl (i a)) = f (.inr (j a)))
    (only : ∀ u v, f u = f v → adjunctionMk i j u = adjunctionMk i j v) :
    Nonempty (AdjunctionSpace i j ≃ₜ Y) := by
  let F : AdjunctionSpace i j → Y := Quot.lift f (by
    rintro _ _ ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact seams a
    · exact (seams a).symm)
  let p : C(B ⊕ X, AdjunctionSpace i j) :=
    ⟨adjunctionMk i j, (isQuotientMap_adjunctionMk i j).continuous⟩
  have factor : Function.FactorsThrough p f := fun {_ _} h => only _ _ h
  let G := quot.lift p factor
  have gf (u) : G (f u) = p u := DFunLike.congr_fun (quot.lift_comp p factor) u
  refine ⟨{
    toFun := F
    invFun := G
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := (isQuotientMap_adjunctionMk i j).continuous_iff.mpr f.continuous
    continuous_invFun := G.continuous }⟩
  · intro y
    obtain ⟨u, rfl⟩ := (isQuotientMap_adjunctionMk i j).surjective y
    exact gf u
  · intro y
    obtain ⟨u, rfl⟩ := quot.surjective y
    exact congrArg F (gf u)

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index)

noncomputable def tip (z : Bool × Neck.S2) : Pieces E a :=
  ⟨z.1, attached E a z.1 z.2, by
    rw [attached_eq]
    exact ⟨boundary_vertex E _ _, outside E _ (a, z.1)⟩⟩

noncomputable def edge (z : Bool × Neck.S2) : Band := rim z.1 z.2

theorem glued (single : Single E a) (h : Trivial (M.component (middle E a)).Carrier) :
    Nonempty (AdjunctionSpace (tip E a) edge ≃ₜ (M.component (middle E a)).Carrier) := by
  obtain ⟨f, quot, ker⟩ := quotient_map E a single (ends_injective E a h)
  have cross (p : Pieces E a) (z : Band) (rel : Along E a p z) :
      adjunctionMk (tip E a) edge (.inl p) = adjunctionMk (tip E a) edge (.inr z) := by
    obtain ⟨s, x⟩ := p
    have same : tip E a (s, z.val.1) = Sigma.mk s x :=
      congrArg (Sigma.mk s) (Subtype.ext rel.2.symm)
    have hz : edge (s, z.val.1) = z := rel.1.symm
    exact (congrArg (adjunctionCell (tip E a) edge) same.symm).trans
      ((adjunction_coherence (tip E a) edge (s, z.val.1)).trans
        (congrArg (adjunctionLower (i := tip E a) edge) hz))
  refine realize (tip E a) edge f quot (fun z => (ker _ _).mpr ⟨rfl, rfl⟩) ?_
  intro u v eq
  have rel := (ker _ _).mp eq
  cases u <;> cases v
  · exact congrArg (adjunctionCell (tip E a) edge) rel
  · exact cross _ _ rel
  · exact (cross _ _ rel).symm
  · exact congrArg (adjunctionLower (i := tip E a) edge) rel

/-- info: 'Poincare.OneTube.glued' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms glued
end Poincare.OneTube
