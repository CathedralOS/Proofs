import Half

namespace Poincare.Collars
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder
open Flanks Radial Germ Reparametrize Set Metric
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

attribute [local instance] Germ.length_pos sideModel sideSmooth
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool)

local instance : ChartedSpace (EuclideanHalfSpace 3) E.tubes.core := E.capping.coreCharts
local instance : IsManifold (𝓡∂ 3) ∞ E.tubes.core := E.capping.coreSmooth

noncomputable def front := Germ.paste E a s Radial.unit ∘ Germ.includeHalf
noncomputable def outside := front E a s ∘ includeStrip

theorem smooth_front :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (front E a s) := by
  have eq : front E a s =
      E.capping.coreInclusion ∘ Germ.retained E a s Radial.unit :=
    funext fun p => Germ.at_core E a s Radial.unit _ p.2.property.1
  rw [eq]
  exact E.capping.core_embedding.contMDiff.comp (Germ.smooth_retained E a s Radial.unit)

theorem smooth_outside :
    ContMDiff ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) ∞ (outside E a s) :=
  (smooth_front E a s).comp smooth_inclusion

-- The half-open and closed strips have the same derivative rank
-- at the cut. The two commuting triangles use different target models.
theorem outside_rank (p : Strip) :
    Function.Bijective (mfderiv ((𝓡 2).prod (𝓡∂ 1)) (𝓡 3) (outside E a s) p) := by
  let J := (𝓡 2).prod (𝓡∂ 1)
  let K := (𝓡 2).prod 𝓘(ℝ)
  have hj := smooth_inclusion.mdifferentiable (by simp) p
  have hp := (smooth_front E a s).mdifferentiable (by simp) (includeStrip p)
  have hq := smooth_read.mdifferentiable (by simp) (includeStrip p)
  let T : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1) →L[ℝ] Space :=
    mfderiv J (𝓡 3) (outside E a s) p
  have inj : Function.Injective T := by
    refine restricted (mfderiv J J includeStrip p)
      (mfderiv J (𝓡 3) (front E a s) (includeStrip p))
      (mfderiv J K readClosed (includeStrip p)) T (mfderiv J K readStrip p)
      ?_ ?_ (Germ.half_injective E a s Radial.unit _) (read_rank p)
    · exact fun u => DFunLike.congr_fun (mfderiv_comp p hp hj) u
    exact fun u => (DFunLike.congr_fun (mfderiv_comp p hq hj) u).symm
  exact (T.toLinearMap.linearEquivOfInjective inj
    (by simp [Space, Module.finrank_prod])).bijective

noncomputable def zeroPoint (z : Neck.S2) : Strip :=
  (z, ⟨0, le_rfl, Germ.length_pos.out⟩)

theorem outside_zero (z : Neck.S2) :
    outside E a s (zeroPoint z) = E.capping.cap (a, s) (sphereToClosedCell z) := by
  have eq : ray (Germ.shellPoint (z, Radial.zero)) = sphereToClosedCell z := by
    apply Subtype.ext
    change (Germ.shellPoint (z, Radial.zero)).2.val • z.val = z.val
    rw [Germ.on_cap (z, Radial.zero) le_rfl]
    simp only [Radial.zero, add_zero, one_smul]
  exact (Germ.at_cap E a s Radial.unit (z, Radial.zero) le_rfl).trans
    (congrArg (E.capping.cap (a, s)) eq)

attribute [local instance] Reparametrize.cell3 Reparametrize.smoothCell3

theorem outside_injective : Function.Injective (fun z => outside E a s (zeroPoint z)) := by
  intro p q h
  change outside E a s (zeroPoint p) = outside E a s (zeroPoint q) at h
  rw [outside_zero, outside_zero] at h
  have e := (E.capping.cap_embedding (a, s)).isEmbedding.injective h
  exact Subtype.ext (congrArg (Subtype.val : ClosedCell 3 → Space) e)

end Poincare.Collars
