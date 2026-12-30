import Radius

namespace Poincare.Flanks
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Cylinder Set
open ConnectedSumQuotient
open scoped Manifold ContDiff
universe u

theorem dilation : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞
    (fun p : ringDomain => (4 : ℝ) • p.val) := by
  let f : Model ≃ Model := ⟨fun x => (4 : ℝ) • x, fun y => (1 / 4 : ℝ) • y,
    fun x => by simp [smul_smul], fun y => by simp [smul_smul]⟩
  let d : Model ≃ₘ⟮𝓡 3, 𝓡 3⟯ Model :=
    ⟨f, (contDiff_const.smul contDiff_id).contMDiff, (contDiff_const.smul contDiff_id).contMDiff⟩
  intro p
  exact (inclusion ringDomain p).comp (𝓡 3) Model (d.isLocalDiffeomorph _)

variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)
variable (a : E.tubes.Index) (s : Bool) (y : State E)

noncomputable local instance cell : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- The quarter chart of the retained embedding extends all the way to
-- radius four, although the puncture uses only the unit ball.
theorem annular (hy : Good E y) (gone : a ∉ y.1) (keep : vertex E a s ∈ y.2) :
    let _ := Patches.atlas E y hy
    ∃ f : ringDomain → stage E y, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f ∧
      ∀ p, (f p).val = annulus E a s (polar p) := by
  let _ := Patches.atlas E y hy
  have := Patches.smooth E y hy
  obtain ⟨g, hg, eq⟩ := Poincare.Embedding.retained E y hy a s gone keep
  obtain ⟨c, source, _, eval⟩ :=
    Manifold.exists_ballChart_quarter_of_closedCell_embedding (m := 2) g hg
  refine ⟨fun p => c.chart ((4 : ℝ) • p.val), ?_, ?_⟩
  · intro p
    have h : (4 : ℝ) • p.val ∈ c.chart.source := by
      rw [source, Metric.mem_ball, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith [(bounds p).2]
    exact (dilation p).comp (𝓡 3) _ (c.chart.isLocalDiffeomorphAt _ _ _ h)
  intro p
  have id : (1 / 4 : ℝ) • ((4 : ℝ) • p.val) = p.val := by rw [smul_smul]; norm_num
  refine (congrArg Subtype.val (eval _ (by rw [id]; exact (bounds p).2))).trans ?_
  refine (congrArg (fun z => (g z).val) (Subtype.ext (id.trans (recover p).symm))).trans ?_
  exact eq _

end Poincare.Flanks
