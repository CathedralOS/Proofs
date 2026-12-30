import Ray
import InteriorsSource.ClosedBall.BallChart

namespace Poincare.Interiors
open DifferentialGeometry.Topology Set
open scoped Manifold ContDiff

noncomputable def inner : Radius := ⟨1 / 4, le_rfl, by norm_num⟩
noncomputable def outer : Radius := ⟨1, by norm_num, le_rfl⟩

variable {X : Type*} [TopologicalSpace X] [ChartedSpace Model X] [IsManifold (𝓡 3) ∞ X]
noncomputable local instance cell : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- Normalize the chart on the open unit cap. Its unit sphere now lies
-- strictly inside that cap. Keep the whole closed annulus outside it.
theorem quarter (g : Recap.Ball → X) (hg : Manifold.IsSmoothEmbedding (𝓡∂ 3) (𝓡 3) ∞ g) :
    ∃ c : BallChart 3 (𝓡 3) X,
      c.chart.source = Metric.ball 0 4 ∧
      (∀ z : Recap.Ball, g z ∉ c.chart '' Metric.ball 0 1 ↔ z ∈ range ray) ∧
      (c.chart '' Metric.ball 0 1 ⊆ range g) ∧
      ∀ p, (c.boundaryMap p).val = g (ray (p, inner)) := by
  obtain ⟨c, src, _, eq⟩ := Manifold.exists_ballChart_quarter_of_closedCell_embedding (m := 2) g hg
  have shrink (v : Model) : ‖(1 / 4 : ℝ) • v‖ = ‖v‖ / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    ring
  have small (v : Model) (hv : v ∈ Metric.ball 0 1) : ‖(1 / 4 : ℝ) • v‖ < 1 / 4 := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [shrink]; linarith
  have hit (z : Recap.Ball) : g z ∈ c.chart '' Metric.ball 0 1 ↔ ‖z.val‖ < 1 / 4 := by
    constructor
    · rintro ⟨v, hv, same⟩
      have lo := small v hv
      rw [eq v (by linarith)] at same
      rw [← hg.isEmbedding.injective same]
      exact lo
    intro hz
    let v := (4 : ℝ) • z.val
    have hv : v ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    have scale : (1 / 4 : ℝ) • v = z.val := by
      dsimp [v]; rw [smul_smul]; norm_num
    exact ⟨v, hv, (eq v (by rw [scale]; linarith)).trans (congrArg g (Subtype.ext scale))⟩
  refine ⟨c, src, fun z => ?_, ?_, ?_⟩
  · rw [hit, not_lt, hit_ray]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨_, (eq v (lt_trans (small v hv) (by norm_num))).symm⟩
  intro p
  have pos : ‖(1 / 4 : ℝ) • p.val‖ < 1 := by
    rw [BallChart.norm_radial p (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
  exact eq p.val pos

end Poincare.Interiors
