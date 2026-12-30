import Sides

namespace Poincare.OneTube
open DifferentialGeometry.Topology Extinction Separation Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index)

-- The two new inner boundaries use the same tube coordinate z.
noncomputable def mouth (s : Bool) (z : Neck.S2) : side E a s := shell E a s (center z)

theorem direct (single : Single E a) (h : Trivial (M.component (middle E a)).Carrier) :
    Nonempty (AdjunctionSpace (mouth E a false) (mouth E a true) ≃ₜ
      (M.component (middle E a)).Carrier) := by
  have inj := ends_injective E a h
  obtain ⟨f, quot, ker⟩ := quotient_map E a single inj
  let Y := (M.component (middle E a)).Carrier
  let : ∀ s, CompactSpace (puncture E a s) := puncture_compact E a single inj
  let : ∀ s, CompactSpace (side E a s) :=
    fun s => (pack_surjective E a s).compactSpace (pack E a s).continuous
  have factor (s) : ∃ g : C(side E a s, Y), ∀ x, g (pack E a s x) = f (embedRaw E a s x) := by
    let q := pack E a s
    have hq := q.continuous.isClosedMap.isQuotientMap q.continuous (pack_surjective E a s)
    let k := f.comp (embedRaw E a s)
    have agrees : Function.FactorsThrough k q :=
      fun {x y} eq => (ker _ _).mpr ((pack_kernel E a s x y).mp eq)
    exact ⟨hq.lift k agrees, fun x => DFunLike.congr_fun (hq.lift_comp k agrees) x⟩
  choose g spec using factor
  have one (s) : Function.Injective (g s) := by
    intro p q eq
    obtain ⟨x, rfl⟩ := pack_surjective E a s p
    obtain ⟨y, rfl⟩ := pack_surjective E a s q
    rw [spec, spec] at eq
    exact (pack_kernel E a s _ _).mpr ((ker _ _).mp eq)
  let G : C(side E a false ⊕ side E a true, Y) :=
    ⟨Sum.elim (g false) (g true), (g false).continuous.sumElim (g true).continuous⟩
  have onto : Function.Surjective G := by
    have contains (s) (p : Raw E a s) : f (embedRaw E a s p) ∈ range G := by
      cases s
      · exact ⟨.inl (pack E a false p), spec _ _⟩
      · exact ⟨.inr (pack E a true p), spec _ _⟩
    intro y
    obtain ⟨⟨s, x⟩ | z, rfl⟩ := quot.surjective y
    · exact contains s (.inl x)
    · obtain ⟨s, w, rfl⟩ := halves z
      exact contains s (.inr w)
  let i := mouth E a false
  let j := mouth E a true
  have meet (p : side E a false) (q : side E a true) (eq : g false p = g true q) :
      adjunctionCell i j p = adjunctionLower j q := by
    obtain ⟨x, rfl⟩ := pack_surjective E a false p
    obtain ⟨y, rfl⟩ := pack_surjective E a true q
    rw [spec, spec] at eq
    obtain ⟨z, rfl, rfl⟩ := opposite E a x y ((ker _ _).mp eq)
    exact adjunction_coherence i j z
  refine realize i j G (G.continuous.isClosedMap.isQuotientMap G.continuous onto) ?_ ?_
  · intro z
    refine (spec false (.inr (center z))).trans (Eq.trans ?_ (spec true (.inr (center z))).symm)
    exact (ker _ _).mpr ((half_meet _ _).mpr ⟨z, rfl, rfl⟩)
  · rintro (x | x) (y | y) eq
    · exact congrArg (adjunctionCell i j) (one false eq)
    · exact meet x y eq
    · exact (meet y x eq.symm).symm
    · exact congrArg (adjunctionLower (i := i) j) (one true eq)

/-- info: 'Poincare.OneTube.two_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms two_components

/-- info: 'Poincare.OneTube.direct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms direct
run_cmd Replay.paths ``direct [`Sides, `Annulus, `Joint, `Puncture, `Ends, `Bridge, `Walk, `Height, `Winding, `CutsBase]
end Poincare.OneTube
