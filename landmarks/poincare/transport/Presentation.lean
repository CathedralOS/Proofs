namespace Poincare
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped Manifold ContDiff
universe u

-- The quotient map is a local diffeomorphism even before using π₁.
theorem standard_factor (M : Label.{u}) (h : isStandardFactor M) : Standard (forget M) := by
  rcases h with ⟨G, ⟨f⟩⟩ | ⟨f, _⟩
  · exact Or.inl ⟨f.val.symm ∘ G.projection, fun x =>
      (G.projection_isLocalDiffeomorph x).comp (K := 𝓡 3) (P := M.Carrier)
        (f.val.symm.isLocalDiffeomorph _)⟩
  · exact Or.inr ⟨f.toHomeomorph⟩

def Presentations : Prop :=
  ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace Model M] [IsManifold (𝓡 3) ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M] [SimplyConnectedSpace M],
    isPoincareStandard M

theorem reconstruct (h : Presentations.{u}) : Atlas.Reconstruction.{u} := by
  intro M _ _ _ _ _ _ _
  obtain ⟨P⟩ := h M
  exact ⟨P.factors, fun F hF => standard_factor F (P.standard F hF), ⟨P.diffeomorph⟩⟩

theorem from_presentation (h : Presentations.{0}) (approximation : PLApproximationManifold.{0} 3)
    (model : PLSmoothingModelCompact.{0} 3) : Problem.Target :=
  from_factors (reconstruct h) approximation model

#print axioms standard_factor
#print axioms reconstruct
#print axioms from_presentation

open Lean in
run_cmd do
  for (src, dst) in [(``standard_factor, ``SphericalSpaceFormGroup.projection_isLocalDiffeomorph),
      (``reconstruct, ``standard_factor), (``from_presentation, ``reconstruct),
      (``from_presentation, ``from_factors)] do
    let some body := (← getConstInfo src).value? (allowOpaque := true)
      | throwError "Missing proof of {src}"
    unless body.getUsedConstantsAsSet.contains dst do
      throwError "Proof of {src} no longer uses {dst}"

end Poincare
