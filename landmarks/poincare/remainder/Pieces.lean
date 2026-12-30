import Bases
import Collar

namespace Poincare.Remainder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Set
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q) (a : E.tubes.Index) (s : Bool)

-- Both open sets are recovered from their closed bases by adding
-- the cylinder and excluding the opposite base.
theorem halves :
    let C := M.componentSet (middle E a)
    let L := tipBase E a s
    let T := trunk E a s
    let D := range (band E a)
    ((C ∩ T ∪ D) \ L = C \ L) ∧ ((L ∪ D) \ T = C \ T) := by
  have contained : tipBase E a s ⊆ M.componentSet (middle E a) := by
    obtain ⟨p, base, ends⟩ := source_map E
    rintro _ ⟨x, hx, rfl⟩
    exact (base x).symm.trans ((congrArg p hx).trans (ends a s))
  have cyl : range (band E a) ⊆ M.componentSet (middle E a) := by
    rintro _ ⟨z, rfl⟩
    exact tube_component E a z.val
  have hit : M.componentSet (middle E a) \ (tipBase E a s ∪ trunk E a s) ⊆ range (band E a) := by
    rw [open_overlap]
    rintro _ ⟨z, ⟨lo, hi⟩, rfl⟩
    exact ⟨⟨z, lo.le, hi.le⟩, rfl⟩
  dsimp only
  grind

theorem tip_transfer (leaf : Terminal E a s) (h : IsSimplyConnected (tipBase E a s)) :
    IsSimplyConnected (puncture E a s) := by
  let : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
  let F := E.capping.coreInclusion
  let S := F ⁻¹' E.capped.componentSet (vertex E a s)
  have side : IsSimplyConnected S := Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp h
  rw [punctured E a s leaf, ← Set.image_preimage_eq_inter_range]
  exact E.capping.core_embedding.isEmbedding.isSimplyConnected_image.mpr side

theorem simple_pieces (leaf : Terminal E a s) (h : Trivial (M.component (middle E a)).Carrier) :
    IsSimplyConnected (puncture E a s) ∧ IsSimplyConnected (rest E a s) ∧
      IsSimplyConnected (M.componentSet (middle E a) ∩ trunk E a s) := by
  let C := M.componentSet (middle E a)
  let : LocallyPathConnectedSpace C :=
    ChartedSpace.locallyPathConnectedSpace Model (M.component (middle E a)).Carrier
  let : ConnectedSpace C := inferInstanceAs (ConnectedSpace (M.component (middle E a)).Carrier)
  have ab := disjoint_bases E a s leaf
  have cover : IsSimplyConnected (C \ (tipBase E a s ∪ trunk E a s)) := by
    unfold C
    rw [open_overlap]
    exact interior_band E a
  have left := relative_side C _ _ h (closed_tip E a s) (closed_trunk E a s) ab cover
  have right := relative_side C _ _ h (closed_trunk E a s) (closed_tip E a s) ab.symm
    (by rw [union_comm]; exact cover)
  rw [← (halves E a s).1] at left
  rw [← (halves E a s).2] at right
  have opposite (p : Neck.S2) : band E a (rim (!s) p) ∈ C ∩ trunk E a s := by
    refine ⟨tube_component E a _, Or.inr ⟨E.tubes.coreBoundarySphere (a, !s) p, ?_, rfl⟩⟩
    intro eq
    have bad := congrArg Prod.snd (leaf a (!s)
      ((boundary_vertex E (a, !s) p).symm.trans eq))
    cases s <;> contradiction
  have r := close_side E a s _ _ ((M.isClosed_componentSet _).inter (closed_trunk E a s))
    (ab.mono_right inter_subset_right) (fun _ m => (tip_meets E a s leaf m).2)
    (fun _ m => trunk_meets E a s leaf m.2) opposite left
  have l := close_side E a (!s) _ _ (closed_tip E a s) ab.symm
    (fun _ m => trunk_meets E a s leaf m)
    (by rw [Bool.not_not]; exact fun _ m => (tip_meets E a s leaf m).2)
    (by rw [Bool.not_not]; exact rim_tip E a s) right
  rw [rest_eq]
  exact ⟨tip_transfer E a s leaf l.2, r⟩

theorem simple_split (h : Trivial (M.component (middle E a)).Carrier) :
    ∃ b t, middle E b = middle E a ∧ vertex E b t ∈ Side E a s ∧ Terminal E b t ∧
      associated E (middle E a) \ {vertex E b t} = Side E b (!t) ∧
      SimplyConnectedSpace (puncture E b t) ∧ SimplyConnectedSpace (rest E b t) ∧
      SimplyConnectedSpace ↥(M.componentSet (middle E b) ∩ trunk E b t) ∧
      Nonempty (AdjunctionSpace (inner E b t) (outer E b t) ≃ₜ (M.component (middle E a)).Carrier) := by
  obtain ⟨b, t, hb, side, term, rest_eq, _, _, e⟩ := decompose E a s h
  obtain ⟨p, r, core⟩ := simple_pieces E b t term (hb.symm ▸ h)
  exact ⟨b, t, hb, side, term, rest_eq, p, r, core, e⟩

/-- info: 'Poincare.Remainder.simple_pieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simple_pieces

/-- info: 'Poincare.Remainder.simple_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms simple_split

run_cmd Replay.paths ``simple_split [`Projected, `Bridge, `Walk]

end Poincare.Remainder
