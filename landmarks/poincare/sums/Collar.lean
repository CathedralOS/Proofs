namespace Poincare.Neck
open Set DifferentialGeometry.Topology ConnectedSumQuotient
open scoped Manifold ContDiff

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace Model M] [ChartedSpace Model N]
  (c : BallChart 3 (𝓡 3) M) (d : BallChart 3 (𝓡 3) N) (a : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2)

theorem radial_eq {z w : S2} {r s : ℝ} {hr : r ∈ Icc 1 2} {hs : s ∈ Icc 1 2}
    (h : c.radialMap z r hr = c.radialMap w s hs) : r = s ∧ z = w := by
  have hr' := zero_le_one.trans hr.1
  have hs' := zero_le_one.trans hs.1
  have eq : r • z.val = s • w.val := c.chart.toPartialEquiv.injOn
    (mem_chart_source_of_norm_le_two c (by rw [BallChart.norm_radial z hr']; exact hr.2))
    (mem_chart_source_of_norm_le_two c (by rw [BallChart.norm_radial w hs']; exact hs.2))
    (congrArg Subtype.val h)
  exact Transported.radial_unique ℝ S2 Model (fun t x => t • x.val) norm Eq Eq Eq
    (fun _ _ _ => Eq.trans) (fun _ _ x h => congrArg (fun t : ℝ => t • x.val) h.symm)
    (fun _ _ _ => Eq.trans) (fun _ _ => congrArg norm)
    r s z w eq (BallChart.norm_radial z hr').symm (BallChart.norm_radial w hs')
    (fun _ _ h => Subtype.ext (smul_right_injective Model (one_pos.trans_le hr.1).ne' h))
    (r = s ∧ z = w) And.intro

-- At radius zero both poles have the same image, so cancellation would be false.
theorem zero_scale : ¬ Function.Injective (fun x : S2 => (0 : ℝ) • x.val) := by
  let z : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
  intro inj
  have h : z = -z := inj (by simp)
  have he := congrArg (fun x : S2 => x.val 0) h
  norm_num [z] at he

variable [T2Space M] [T2Space N]

theorem outside_boundary (x : c.interior) (z : S2) :
    c.boundaryMap z ≠ c.interiorToPunctured x := by
  intro h
  exact x.2 ⟨z, Metric.sphere_subset_closedBall z.2, congrArg Subtype.val h⟩

theorem radial_interior (z : S2) (r : ℝ) (hr : r ∈ Icc 1 2) :
    c.radialMap z r hr ∈ range c.interiorToPunctured ↔ 1 < r := by
  rcases hr.1.eq_or_lt with he | lt
  · subst r
    rw [BallChart.radialMap_one, lt_self_iff_false, iff_false]
    rintro ⟨x, hx⟩
    exact outside_boundary c x z hx.symm
  · refine iff_of_true ?_ lt
    refine ⟨⟨(c.radialMap z r hr).val, ?_⟩, rfl⟩
    rintro ⟨y, hy, he⟩
    have norm := BallChart.norm_radial z (zero_le_one.trans hr.1)
    have eq : y = r • z.val := c.chart.toPartialEquiv.injOn (c.closedBall_one_subset_source hy)
      (mem_chart_source_of_norm_le_two c (norm.le.trans hr.2)) he
    exact lt.not_ge (by simpa [Metric.mem_closedBall, eq, norm] using hy)

theorem disjoint_sides : Disjoint (range (interiorLeft c d a)) (range (interiorRight c d a)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x, rfl⟩ ⟨y, h⟩
  exact inl_ne_inr_of_forall c d a.toHomeomorph _ _
    (fun z hz => (outside_boundary c x z hz).elim) h.symm

omit [T2Space N] in
theorem positive (p : CollarDomain) :
    collarMap c d a p ∈ range (interiorLeft c d a) ↔ 0 < p.2.val := by
  rcases le_or_gt 0 p.2.val with h | h
  · rw [collarMap_of_nonneg c d a p h, ← add_lt_add_iff_left (1 : ℝ), add_zero,
      ← radial_interior c p.1 (1 + p.2.val)
        ⟨(collar_left_radius p.2 h).1, (collar_left_radius p.2 h).2.le.trans (by norm_num)⟩]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, inl_injective c d a.toHomeomorph hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg (inl c d a.toHomeomorph) hx⟩
  · rw [collarMap_of_neg c d a p h, iff_false_intro h.le.not_gt, iff_false]
    rintro ⟨x, hx⟩
    exact inl_ne_inr_of_forall c d a.toHomeomorph _ _
      (fun z hz => (outside_boundary c x z hz).elim) hx

omit [T2Space M] in
theorem negative (p : CollarDomain) :
    collarMap c d a p ∈ range (interiorRight c d a) ↔ p.2.val < 0 := by
  rcases le_or_gt 0 p.2.val with h | h
  · rw [collarMap_of_nonneg c d a p h, iff_false_intro h.not_gt, iff_false]
    rintro ⟨y, hy⟩
    exact inl_ne_inr_of_forall c d a.toHomeomorph _ _
      (fun z _ => outside_boundary d y (a z)) hy.symm
  · rw [collarMap_of_neg c d a p h, iff_true_intro h, iff_true]
    obtain ⟨y, hy⟩ := (radial_interior d (a p.1) (1 - p.2.val)
      ⟨(collar_right_radius p.2 h.le).1,
        (collar_right_radius p.2 h.le).2.le.trans (by norm_num)⟩).mpr (by linarith)
    exact ⟨y, congrArg (inr c d a.toHomeomorph) hy⟩

omit [T2Space M] in
theorem collar_injective : Function.Injective (collarMap c d a) := by
  intro p q eq
  have sign : p.2.val < 0 ↔ q.2.val < 0 := by rw [← negative c d a, eq, negative]
  by_cases h : p.2.val < 0
  · rw [collarMap_of_neg c d a p h, collarMap_of_neg c d a q (sign.mp h)] at eq
    obtain ⟨r, z⟩ := radial_eq d (inr_injective c d a.toHomeomorph eq)
    exact Prod.ext (a.injective z) (Subtype.ext (by linarith))
  · rw [collarMap_of_nonneg c d a p (le_of_not_gt h),
      collarMap_of_nonneg c d a q (le_of_not_gt (mt sign.mpr h))] at eq
    obtain ⟨r, z⟩ := radial_eq c (inl_injective c d a.toHomeomorph eq)
    exact Prod.ext z (Subtype.ext (by linarith))

theorem slab {X : Type*} [TopologicalSpace X] {f : CollarDomain → X} {U : Set X}
    (hf : Topology.IsEmbedding f) {l r : ℝ} (lt : l < r)
    (sub : Ioo l r ⊆ (collarInterval : Set ℝ))
    (test : ∀ p, f p ∈ U ↔ p.2.val ∈ Ioo l r) : IsSimplyConnected (range f ∩ U) := by
  let T : Set collarInterval := Subtype.val ⁻¹' Ioo l r
  have eq : f ⁻¹' U = (univ : Set S2) ×ˢ T := by
    ext p
    exact (test p).trans ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  have ran : Ioo l r ⊆ range (Subtype.val : collarInterval → ℝ) :=
    fun x hx => ⟨⟨x, sub hx⟩, rfl⟩
  let e : T ≃ₜ Ioo l r := Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange ran
  let : ContractibleSpace (Ioo l r) := (convex_Ioo l r).contractibleSpace (nonempty_Ioo.mpr lt)
  have : SimplyConnectedSpace (S2 × Ioo l r) := band
  rw [← image_preimage_eq_range_inter, hf.isSimplyConnected_image, eq]
  exact ((Homeomorph.Set.prod univ T).trans
    ((Homeomorph.Set.univ _).prodCongr e)).toHomotopyEquiv.simplyConnectedSpace

theorem collar_simple {X : Type*} [TopologicalSpace X] {f : CollarDomain → X}
    (hf : Topology.IsEmbedding f) : IsSimplyConnected (range f) := by
  let : ContractibleSpace (↥collarInterval) :=
    (convex_Ioo (-(1 / 2 : ℝ)) (1 / 2)).contractibleSpace ⟨0, by constructor <;> norm_num⟩
  have : SimplyConnectedSpace CollarDomain := band
  exact hf.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

end Poincare.Neck
