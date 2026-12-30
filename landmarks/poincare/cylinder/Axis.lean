import Half

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient
variable (a : E.tubes.Index) (s : Bool)

noncomputable def signed (s : Bool) (t : ℝ) : ℝ := if s then t / 3 else -t / 3

theorem bound (t : collarInterval) : signed s t.val ∈ Icc (-1 : ℝ) 1 := by
  have lo := t.property.1
  have hi := t.property.2
  cases s <;> simp [signed] <;> constructor <;> linarith

noncomputable def axis (s : Bool) (t : collarInterval) : Icc (-2 : ℝ) 2 :=
  ⟨signed s t.val, Icc_subset_Icc (by norm_num) (by norm_num) (bound s t)⟩

theorem smooth_axis : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ (axis s) := by
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  have val : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (Subtype.val : collarInterval → ℝ) :=
    contMDiff_subtype_val
  have scaled : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t : collarInterval => signed s t.val) := by
    cases s
    · exact val.neg.div_const 3
    exact val.div_const 3
  exact ⟨scaled.continuous.subtype_mk (fun t => (axis s t).property), scaled⟩

noncomputable def axial (p : CollarDomain) : Band :=
  ⟨(E.capping.attaching (a, s) p.1, axis s p.2), bound s p.2⟩

theorem smooth_tube : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞
    (fun p : CollarDomain => band E a (axial E a s p)) := by
  have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod (𝓡∂ 1)) ∞
      (fun p : CollarDomain => (axial E a s p).val) :=
    ((E.capping.attaching (a, s)).contMDiff.comp contMDiff_fst).prodMk
      ((smooth_axis s).comp contMDiff_snd)
  exact (E.tubes.smooth a).contMDiff.comp h

end Poincare.Cylinder
