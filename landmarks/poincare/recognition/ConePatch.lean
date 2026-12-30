import ConePlacement
import Normalize

namespace Poincare.Cone
open DifferentialGeometry.Topology ConnectedSumQuotient ThreeManifold.ConnectedSum
open scoped Manifold ContDiff
universe u v

variable {X : Type u} [TopologicalSpace X] [ChartedSpace Model X]
    {Y : Type v} [TopologicalSpace Y] [ChartedSpace Model Y]

theorem Patched.ofDiffeomorph (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Poincare.Sphere) : Patched X := by
  let x := D.symm (Classical.arbitrary Poincare.Sphere)
  exact ⟨D.toHomeomorph, x, D.isLocalDiffeomorph x⟩

theorem Patched.pullback (p : Patched Y) (D : X ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y) : Patched X := by
  obtain ⟨H, y, reg⟩ := p
  have h : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ H (D (D.symm y)) := by
    rw [D.apply_symm_apply]; exact reg
  exact ⟨D.toHomeomorph.trans H, D.symm y,
    (D.isLocalDiffeomorph (D.symm y)).comp (K := 𝓡 3) (P := Poincare.Sphere) h⟩

/-- A regular point survives on the interior of the left summand. -/
theorem patched_sum [T2Space X] [T2Space Y]
    [IsManifold (𝓡 3) ∞ X] [IsManifold (𝓡 3) ∞ Y]
    (c : BallChart 3 (𝓡 3) X) (d : BallChart 3 (𝓡 3) Y)
    (a : Neck.S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Neck.S2) (near : Patched X) (far : Patched Y) :
    let _ := csChartedSpace c d a.toHomeomorph
    Patched (ConnectedSumQuotient c d a.toHomeomorph) := by
  let _ := csChartedSpace c d a.toHomeomorph
  obtain ⟨s⟩ := near.round
  obtain ⟨t⟩ := far.round
  let _ : CompactSpace X := s.symm.surjective.compactSpace s.symm.continuous
  let _ : CompactSpace Y := t.symm.surjective.compactSpace t.symm.continuous
  let P := Classical.arbitrary Poincare.Sphere
  have hd := far.exterior d P (fun chart => Binary.normalize chart P)
  obtain ⟨H, fixed⟩ := refill c d a.toHomeomorph hd
  let u : c.interior := ⟨(leftDefault c (by decide) : X), leftDefault_mem_interior c (by decide)⟩
  let i := interiorLeft c d a
  have inc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i u :=
    interiorLeft_isLocalDiffeomorph' c d a u
  have identity : H ∘ i = (Subtype.val : c.interior → X) :=
    funext fun x => fixed (c.interiorToPunctured x)
  have comp : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (H ∘ i) u := by
    rw [identity]
    exact isLocalDiffeomorphAt_subtype_val c.interior u
  have reg := Binary.cancel u inc comp
  obtain ⟨S, smooth⟩ := near.atPoint (H (i u))
  exact ⟨H.trans S, i u, reg.comp (K := 𝓡 3) (P := Poincare.Sphere) smooth⟩

/-- info: 'Poincare.Cone.patched_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms patched_sum

end Poincare.Cone
