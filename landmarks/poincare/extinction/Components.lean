namespace Poincare.Extinction
open DifferentialGeometry.Topology
open scoped Manifold ContDiff
universe u

abbrev Stage := ClosedOrientedManifold.{u} 3

-- A clopen retract restricts to a diffeomorphism of components.
theorem retract_component {M N : Stage.{u}} (i : N.Carrier → M.Carrier)
    (r : M.Carrier → N.Carrier) (hi : ContMDiff (𝓡 3) (𝓡 3) ∞ i)
    (hr : ContMDiff (𝓡 3) (𝓡 3) ∞ r) (left : Function.LeftInverse r i)
    (C : ConnectedComponents M.Carrier)
    (right : ∀ x : M.componentOpen C, i (r x.val) = x.val) :
    ∃ K, Nonempty ((M.component C).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (N.component K).Carrier) := by
  let K := hr.continuous.connectedComponentsMap C
  have rk : ∀ x : M.componentOpen C, r x.val ∈ N.componentOpen K :=
    fun x => congrArg hr.continuous.connectedComponentsMap x.property
  have ic : ∀ y : N.componentOpen K, i y.val ∈ M.componentOpen C := by
    intro y
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe C
    refine (congrArg hi.continuous.connectedComponentsMap y.property).trans ?_
    change ConnectedComponents.mk (i (r x)) = ConnectedComponents.mk x
    exact congrArg _ (right ⟨x, rfl⟩)
  refine ⟨K, ⟨{
    toEquiv := {
      toFun := fun x => ⟨r x.val, rk x⟩
      invFun := fun y => ⟨i y.val, ic y⟩
      left_inv := fun x => Subtype.ext (right x)
      right_inv := fun y => Subtype.ext (left y.val) }
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }⟩⟩
  · exact (ContMDiff.subtypeVal_comp_iff (N.componentOpen K) _).mp (hr.comp contMDiff_subtype_val)
  · exact (ContMDiff.subtypeVal_comp_iff (M.componentOpen C) _).mp (hi.comp contMDiff_subtype_val)

theorem cap_component {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
    (K : ConnectedComponents E.capped.Carrier) :
    (∃ C, Nonempty ((E.capped.component K).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (Q.component C).Carrier)) ∨
    (∃ C, Nonempty ((E.capped.component K).Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ (E.discarded.component C).Carrier)) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
  let e := E.presentation
  have mem (z : E.capped.componentOpen (ConnectedComponents.mk x)) :
      e z.val ∈ connectedComponent (e x) :=
    ConnectedComponents.coe_eq_coe'.mp (congrArg e.continuous.connectedComponentsMap z.property)
  cases hx : e x with
  | inl q =>
    left
    refine retract_component (M := E.capped) (N := Q) (e.symm ∘ Sum.inl)
      (Sum.elim id (fun _ => q) ∘ e) (e.symm.contMDiff.comp ContMDiff.inl)
      ((contMDiff_id.sumElim contMDiff_const).comp e.contMDiff)
      (fun y => by simp) _ ?_
    intro z
    obtain ⟨a, ha⟩ := isPreconnected_connectedComponent.subset_isClopen
      isClopen_range_inl ⟨e x, mem_connectedComponent, ⟨q, hx.symm⟩⟩ (mem z)
    simp only [Function.comp_apply, ← ha, Sum.elim_inl, id_eq]
    exact (congrArg e.symm ha).trans (e.symm_apply_apply _)
  | inr d =>
    right
    refine retract_component (M := E.capped) (N := E.discarded) (e.symm ∘ Sum.inr)
      (Sum.elim (fun _ => d) id ∘ e) (e.symm.contMDiff.comp ContMDiff.inr)
      ((contMDiff_const.sumElim contMDiff_id).comp e.contMDiff)
      (fun y => by simp) _ ?_
    intro z
    obtain ⟨a, ha⟩ := isPreconnected_connectedComponent.subset_isClopen
      isClopen_range_inr ⟨e x, mem_connectedComponent, ⟨d, hx.symm⟩⟩ (mem z)
    simp only [Function.comp_apply, ← ha, Sum.elim_inr, id_eq]
    exact (congrArg e.symm ha).trans (e.symm_apply_apply _)

end Poincare.Extinction
