namespace Poincare.Neck
open Set DifferentialGeometry.Topology ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace Model M] [ChartedSpace Model N] [T2Space M] [T2Space N]
  (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)

-- Neither punctured interior contains the seam. Omitting the collar loses points.
theorem missed_seam (z : S2) :
    collarMap c d a (z, ⟨0, by constructor <;> norm_num [collarInterval]⟩) ∉
      range (interiorLeft c d a) ∪ range (interiorRight c d a) := by
  rw [mem_union, positive, negative]
  exact not_or.mpr ⟨lt_irrefl _, lt_irrefl _⟩

variable [ConnectedSpace M] [ConnectedSpace N]

theorem quotient_free
    (hl : Topology.IsOpenEmbedding (interiorLeft c d a))
    (hr : Topology.IsOpenEmbedding (interiorRight c d a))
    (hc : Topology.IsOpenEmbedding (collarMap c d a))
    (x : M) (y : N) (z : ConnectedSumQuotient c d a.toHomeomorph) :
    Nonempty (FundamentalGroup _ z ≃* Monoid.Coprod (FundamentalGroup M x) (FundamentalGroup N y)) := by
  let A := range (interiorLeft c d a)
  let B := range (interiorRight c d a)
  let D := range (collarMap c d a)
  have cover : A ∪ D ∪ B = univ := by
    apply eq_univ_of_forall
    intro q
    rcases interior_collar_cover c d a q with left | right | middle
    · exact .inl (.inl left)
    · exact .inr right
    · exact .inl (.inr middle)
  have left : IsSimplyConnected (A ∩ D) := by
    rw [inter_comm]
    refine slab hc.isEmbedding (by norm_num : (0 : ℝ) < 1 / 2) ?_ ?_
    · exact fun _ ht => ⟨(by norm_num : -(1 / 2 : ℝ) < 0).trans ht.1, ht.2⟩
    · intro p
      exact (positive c d a p).trans ⟨fun h => ⟨h, p.2.2.2⟩, fun h => h.1⟩
  have right : IsSimplyConnected (D ∩ B) := by
    refine slab hc.isEmbedding (by norm_num : -(1 / 2 : ℝ) < 0) ?_ ?_
    · exact fun _ ht => ⟨ht.1, ht.2.trans (by norm_num)⟩
    · intro p
      exact (negative c d a p).trans ⟨fun h => ⟨p.2.2.1, h⟩, fun h => h.2⟩
  have := path_interior c
  have := path_interior d
  let e := hl.isEmbedding.toHomeomorph
  let f := hr.isEmbedding.toHomeomorph
  have : PathConnectedSpace A := e.pathConnectedSpace
  have : PathConnectedSpace B := f.pathConnectedSpace
  let p := Classical.arbitrary (↥c.interior)
  let q := Classical.arbitrary (↥d.interior)
  obtain ⟨group⟩ := bridge hl.isOpen_range hr.isOpen_range hc.isOpen_range cover
    (disjoint_sides c d a) (collar_simple hc.isEmbedding) left right z (e p) (f q)
  obtain ⟨l⟩ := remove_ball c x p
  obtain ⟨r⟩ := remove_ball d y q
  exact ⟨group.trans (((move e.symm _ p).trans l.symm).coprodCongr
    ((move f.symm _ q).trans r.symm))⟩

end Poincare.Neck
