import Graph
import Tube

namespace Poincare.Radial
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Flanks Set
open ConnectedSumQuotient
open scoped Manifold ContDiff Topology
universe u

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (v : Speed)

-- Take the transition between the old tube and the proposed chart of
-- the capped manifold. Only a neighborhood of height zero is used.
theorem matching (join : Bicollar E a s v) (w : Neck.S2) :
    ∃ k : PartialDiffeomorph (𝓡 3) (𝓡 3) E.capped.Carrier M.Carrier ∞,
      E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) w) ∈ k.source ∧
      ∀ p ∈ k.source, Paired E a s v p (k p) := by
  obtain ⟨z, rfl⟩ := (E.capping.attaching (a, s)).surjective w
  let p : CollarDomain := (z, zero)
  obtain ⟨C, ⟨i, hi, ei⟩, eq⟩ := join z
  obtain ⟨j, hj, ej⟩ := regular E a s v p
  have center : C p =
      E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s) (E.capping.attaching (a, s) z)) := by
    obtain ⟨b, hb, h⟩ := eq.self_of_nhds.1 (show (0 : ℝ) ≤ 0 from le_rfl)
    exact hb.trans (congrArg E.capping.coreInclusion
      (Subtype.ext (h.symm.trans (at_zero E a s v z))))
  have nearby : ∀ᶠ q in 𝓝 p, Paired E a s v (i q) (j q) := by
    have ht : Continuous (fun q : CollarDomain => q.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have high : ∀ᶠ q in 𝓝 p, -(1 / 4 : ℝ) < q.2.val :=
      ht.continuousAt (lt_mem_nhds (show -(1 / 4 : ℝ) < p.2.val by norm_num [p, zero]))
    filter_upwards [eq, high, i.open_source.mem_nhds hi, j.open_source.mem_nhds hj] with q h b l r
    rw [← ei l, ← ej r]
    rcases le_total 0 q.2.val with hq | hq
    · exact Or.inl (h.1 hq)
    obtain ⟨t, e, ht⟩ := h.2 hq
    exact Or.inr ⟨(q.1, t), ht, from_cap E a s v q t (by linarith) e⟩
  let k := i.symm.trans j
  have hh : i p ∈ k.source :=
    ⟨i.toPartialEquiv.map_source hi,
      show i.symm (i p) ∈ j.source from (i.toPartialEquiv.left_inv hi).symm ▸ hj⟩
  have cont := i.symm.contMDiffOn_toFun.continuousOn.continuousAt
    (i.symm.open_source.mem_nhds (i.toPartialEquiv.map_source hi))
  have near : ∀ᶠ b in 𝓝 (i p), Paired E a s v (i (i.symm b)) (j (i.symm b)) := by
    have h : ∀ᶠ q in 𝓝 (i.symm (i p)), Paired E a s v (i q) (j q) := by
      rw [show i.symm (i p) = p from i.toPartialEquiv.left_inv hi]
      exact nearby
    exact cont.eventually h
  obtain ⟨O, fit, ho, start⟩ := mem_nhds_iff.mp near
  refine ⟨narrow k O ho, ?_, ?_⟩
  · change E.capping.coreInclusion (E.tubes.coreBoundarySphere (a, s)
      (E.capping.attaching (a, s) z)) ∈ (narrow k O ho).source
    rw [← center, show C p = i p from ei hi]
    exact ⟨hh, start⟩
  intro b hb
  have e : i (i.symm b) = b := i.toPartialEquiv.right_inv hb.1.1
  have h : Paired E a s v (i (i.symm b)) (j (i.symm b)) := fit hb.2
  rw [e] at h
  exact h

end Poincare.Radial
