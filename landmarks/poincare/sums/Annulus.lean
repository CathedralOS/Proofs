namespace Poincare.Neck
open Set Metric DifferentialGeometry.Topology
open scoped Manifold

noncomputable abbrev S2 := Metric.sphere (0 : Model) 1

theorem band {I : Type*} [TopologicalSpace I] [ContractibleSpace I] :
    SimplyConnectedSpace (S2 × I) := by
  have : SimplyConnectedSpace S2 := simplyConnectedSpace_sphere_of_two_le (k := 2) (by decide)
  exact (((ContinuousMap.HomotopyEquiv.refl S2).prodCongr
    (ContractibleSpace.hequiv_unit I).some).trans
    (Homeomorph.prodUnique S2 Unit).toHomotopyEquiv).simplyConnectedSpace

noncomputable abbrev shell := {x : Model | 1 < ‖x‖ ∧ ‖x‖ < 2}

noncomputable def polar : shell ≃ₜ S2 × Ioo (1 : ℝ) 2 := by
  have pos (x : shell) : 0 < ‖x.val‖ := one_pos.trans x.2.1
  have rad (p : S2 × Ioo (1 : ℝ) 2) : ‖p.2.val • p.1.val‖ = p.2.val :=
    BallChart.norm_radial _ (zero_le_one.trans p.2.2.1.le)
  exact {
    toFun := fun x => (⟨‖x.val‖⁻¹ • x.val, by
      rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pos x)), inv_mul_cancel₀ (pos x).ne']⟩, ⟨‖x.val‖, x.2⟩)
    invFun := fun p => ⟨p.2.val • p.1.val, by
      show 1 < ‖_‖ ∧ ‖_‖ < 2
      rw [rad p]
      exact p.2.2⟩
    left_inv := fun x => Subtype.ext (smul_inv_smul₀ (pos x).ne' _)
    right_inv := fun p => by
      refine Prod.ext (Subtype.ext ?_) (Subtype.ext (rad p))
      change ‖p.2.val • p.1.val‖⁻¹ • (p.2.val • p.1.val) = _
      rw [rad p, inv_smul_smul₀ (one_pos.trans p.2.2.1).ne']
    continuous_toFun := by
      apply Continuous.prodMk <;> apply Continuous.subtype_mk
      · exact (continuous_subtype_val.norm.inv₀ fun x => (pos x).ne').smul continuous_subtype_val
      · exact continuous_subtype_val.norm
    continuous_invFun := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp continuous_snd).smul (continuous_subtype_val.comp continuous_fst)
  }

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Model M]
  (c : BallChart 3 (𝓡 3) M)

noncomputable abbrev largeBall := c.chart '' ball 0 2

theorem outer_source : ball 0 2 ⊆ c.chart.source :=
  ball_subset_closedBall.trans c.closedBall_subset_source

theorem outer_open : IsOpen (largeBall c) :=
  c.chart.toOpenPartialHomeomorph.isOpen_image_of_subset_source isOpen_ball (outer_source c)

variable [T2Space M]

theorem outer_cover : (c.interior : Set M) ∪ largeBall c = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases h : x ∈ c.chart '' closedBall 0 1
  · exact .inr (image_mono (closedBall_subset_ball (by norm_num : (1 : ℝ) < 2)) h)
  · exact .inl h

theorem shell_image : c.chart '' shell = (c.interior : Set M) ∩ largeBall c := by
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    have mem : y ∈ ball (0 : Model) 2 := by simpa [mem_ball] using hy'
    refine ⟨?_, ⟨y, mem, rfl⟩⟩
    rintro ⟨z, hz, he⟩
    have eq := c.chart.toPartialEquiv.injOn (c.closedBall_one_subset_source hz)
      (outer_source c mem) he
    exact hy.not_ge (by simpa [eq, mem_closedBall] using hz)
  · rintro ⟨h, y, hy, rfl⟩
    refine ⟨y, ⟨?_, by simpa [mem_ball] using hy⟩, rfl⟩
    exact lt_of_not_ge fun h' => h ⟨y, by simpa [mem_closedBall] using h', rfl⟩

theorem overlap : IsSimplyConnected ((c.interior : Set M) ∩ largeBall c) := by
  have src : shell ⊆ c.chart.source := fun x hx =>
    outer_source c (by simpa [mem_ball] using hx.2)
  let e := c.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource src (shell_image c)
  let : ContractibleSpace (Ioo (1 : ℝ) 2) :=
    (convex_Ioo _ _).contractibleSpace ⟨3 / 2, by constructor <;> norm_num⟩
  have : SimplyConnectedSpace (S2 × Ioo (1 : ℝ) 2) := band
  exact (e.symm.trans polar).toHomotopyEquiv.simplyConnectedSpace

omit [T2Space M] in
theorem outer_simple : IsSimplyConnected (largeBall c) := by
  let e := c.chart.toOpenPartialHomeomorph.homeomorphOfImageSubsetSource (outer_source c) rfl
  let : ContractibleSpace (ball (0 : Model) 2) :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  exact e.symm.toHomotopyEquiv.simplyConnectedSpace

variable [ConnectedSpace M]

theorem path_interior : PathConnectedSpace c.interior := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Model M
  exact isPathConnected_iff_pathConnectedSpace.mp (c.interior.isOpen.isConnected_iff_isPathConnected.mp
    (connected_piece c.interior.isOpen (outer_open c) (outer_cover c)
      (overlap c).isPathConnected.isConnected))

theorem remove_ball (x : M) (y : c.interior) :
    Nonempty (FundamentalGroup M x ≃* FundamentalGroup c.interior y) := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Model M
  have : PathConnectedSpace M := PathConnectedSpace.of_locallyPathConnectedSpace
  have := path_interior c
  exact adjoin c.interior.isOpen (outer_open c) (outer_cover c) (overlap c) (outer_simple c) x y

end Poincare.Neck
