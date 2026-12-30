import Regular

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

open ConnectedSumQuotient

-- Detect the derivative in the original smooth patch, including at
-- the middle sphere. The comparison is local, so no global inverse of
-- the partial chart is needed.
theorem local_stage (x : State E) (hx : Good E x) (a : E.tubes.Index) (s : Bool)
    (active : a ∈ x.1) (f : CollarDomain → stage E x)
    (formula : ∀ p, (f p).val = strip E a (axial E a s p)) :
    let _ := Patches.atlas E x hx
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ f := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  let I := (𝓡 2).prod 𝓘(ℝ)
  let g := fun p : CollarDomain => band E a (axial E a s p)
  have cf : Continuous f := by
    apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
    rw [show Subtype.val ∘ f = src E ∘ g from funext formula]
    exact (src E).continuous.comp (smooth_tube E a s).continuous
  have localize (p : CollarDomain) :
      ∃ d : PartialDiffeomorph (𝓡 3) (𝓡 3) (stage E x) M.Carrier ∞,
        f p ∈ d.source ∧ ∀ q, f q ∈ d.source → d (f q) = g q := by
    have h : (f p).val ∈ Patches.outside E x x.1ᶜ := by
      rintro (out | bad)
      · exact Set.disjoint_left.mp (Patches.apart E x hx) (f p).property out
      rw [formula p] at bad
      exact Set.disjoint_left.mp (disjoint_blocks E x.1) (strip_mem E active _) bad
    obtain ⟨d, hd, fit⟩ := Poincare.Embedding.original E x hx (f p) h
    exact ⟨d, hd, fun q hq => (src_emb E).injective ((fit _ hq).trans (formula q))⟩
  have smooth : ContMDiff I (𝓡 3) ∞ f := by
    intro p
    obtain ⟨d, hp, loc⟩ := localize p
    have hg : g p ∈ d.target := by rw [← loc p hp]; exact d.toPartialEquiv.map_source hp
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d.symm (g p) :=
      d.symm.contMDiffOn_toFun.contMDiffAt (d.open_target.mem_nhds hg)
    apply (hd.comp p (smooth_tube E a s).contMDiffAt).congr_of_eventuallyEq
    filter_upwards [cf.continuousAt (d.open_source.mem_nhds hp)] with q hq
    exact (d.toPartialEquiv.left_inv hq).symm.trans (congrArg d.symm (loc q hq))
  refine Manifold.isLocalDiffeomorph_of_injective_mfderiv f smooth ?_ ?_
  · intro p
    obtain ⟨d, hp, loc⟩ := localize p
    have eq : d ∘ f =ᶠ[nhds p] g := by
      filter_upwards [cf.continuousAt (d.open_source.mem_nhds hp)] with q hq
      exact loc q hq
    have inj : Function.Injective (mfderiv I (𝓡 3) (d ∘ f) p) := by
      rw [eq.mfderiv_eq]
      exact regular_tube E a s p
    have hd : ContMDiffAt (𝓡 3) (𝓡 3) ∞ d (f p) :=
      d.contMDiffOn_toFun.contMDiffAt (d.open_source.mem_nhds hp)
    rw [mfderiv_comp p (hd.mdifferentiableAt (by simp)) (smooth.mdifferentiable (by simp) p)] at inj
    intro u v h
    exact inj (congrArg (mfderiv (𝓡 3) (𝓡 3) d (f p)) h)
  · simp [Module.finrank_prod]

end Poincare.Cylinder
