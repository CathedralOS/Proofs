import Interiors

namespace Poincare.Cylinder
open DifferentialGeometry.Topology Extinction Separation OneTube Leaf Prune Patches Interiors Set
open scoped Manifold ContDiff
universe u
variable {M Q : Stage.{u}} (E : SphericalCutCapTransition M Q)

noncomputable def scale (r : ℝ) (hr : r ∈ Icc (1 : ℝ) 2) : Radius :=
  ⟨r / 4, by constructor <;> linarith [hr.1, hr.2]⟩

variable (a : E.tubes.Index) (s : Bool) (x : State E)

def Calibrated [ChartedSpace Model (stage E x)] (c : BallChart 3 (𝓡 3) (stage E x)) : Prop :=
  ∀ p r (hr : r ∈ Icc (1 : ℝ) 2),
    (c.radialMap p r hr).val.val = annulus E a s (p, scale r hr)

noncomputable local instance cell : ChartedSpace (EuclideanHalfSpace 3) (ClosedCell 3) :=
  Handle.closedCellChartedSpaceSucc 2

-- We need the radial equation throughout the chart collar. Its value
-- at the inner boundary alone would not determine a smooth transition.
theorem normalize (hx : Good E x) (A : Set (Ambient E))
    (gone : a ∉ x.1) (keep : vertex E a s ∈ x.2)
    (full : stage E x = A ∪ range (ball E a s))
    (meet : range (ball E a s) ∩ A = range (port E a s)) :
    let _ := Patches.atlas E x hx
    ∃ c : BallChart 3 (𝓡 3) (stage E x), Marked E a s x A c ∧ Calibrated E a s x c := by
  let _ := Patches.atlas E x hx
  have := Patches.smooth E x hx
  obtain ⟨g, hg, eq⟩ := Poincare.Embedding.retained E x hx a s gone keep
  obtain ⟨c, source, _, eval⟩ :=
    Manifold.exists_ballChart_quarter_of_closedCell_embedding (m := 2) g hg
  have small (v : Model) (hv : v ∈ Metric.ball 0 1) : ‖(1 / 4 : ℝ) • v‖ < 1 / 4 := by
    rw [Metric.mem_ball, dist_zero_right] at hv
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    linarith
  have hole (p : stage E x) : p ∈ c.chart '' Metric.ball 0 1 ↔
      ∃ z : Recap.Ball, ‖z.val‖ < 1 / 4 ∧ ball E a s z = p.val := by
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h := small v hv
      exact ⟨⟨_, h.le.trans (by norm_num)⟩, h, (eq _).symm.trans
        (congrArg Subtype.val (eval v (by linarith))).symm⟩
    rintro ⟨z, hz, same⟩
    let v := (4 : ℝ) • z.val
    have hv : v ∈ Metric.ball 0 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      linarith
    have unit : (1 / 4 : ℝ) • v = z.val := by dsimp [v]; rw [smul_smul]; norm_num
    exact ⟨v, hv, (eval v (by rw [unit]; linarith)).trans
      ((congrArg g (Subtype.ext unit)).trans (Subtype.ext ((eq z).trans same)))⟩
  have tuned : Calibrated E a s x c := by
    intro p r hr
    have id : (1 / 4 : ℝ) • (r • p.val) = (ray (p, scale r hr)).val := by
      rw [smul_smul]
      exact congrArg (fun t : ℝ => t • p.val) (show 1 / 4 * r = r / 4 by ring)
    have lo : ‖(1 / 4 : ℝ) • (r • p.val)‖ < 1 := by
      rw [id, ray_norm]
      change r / 4 < 1
      linarith [hr.2]
    exact (congrArg Subtype.val ((eval _ lo).trans (congrArg g (Subtype.ext id)))).trans (eq _)
  refine ⟨c, ⟨source, collar E a s, ?_, outside_end E a s, ?_, outside_meet E a s meet⟩, tuned⟩
  · intro p
    have lo : ‖(1 / 4 : ℝ) • p.val‖ < 1 := by
      rw [BallChart.norm_radial p (by norm_num : (0 : ℝ) ≤ 1 / 4)]; norm_num
    exact (congrArg Subtype.val (eval p.val lo)).trans (eq _)
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    rcases (Set.ext_iff.mp full z.val.val).mp z.val.property with base | ⟨w, hw⟩
    · exact Or.inl base
    have hi : 1 / 4 ≤ ‖w.val‖ :=
      not_lt.mp fun lo => z.property ((hole _).mpr ⟨w, lo, hw⟩)
    obtain ⟨v, rfl⟩ := (hit_ray w).mpr hi
    exact Or.inr ⟨v, hw⟩
  intro h
  have hp : p ∈ stage E x := by
    rw [full]
    rcases h with h | ⟨z, rfl⟩
    · exact Or.inl h
    exact Or.inr ⟨ray z, rfl⟩
  refine ⟨⟨⟨p, hp⟩, ?_⟩, rfl⟩
  intro bad
  obtain ⟨z, lo, eqz⟩ := (hole _).mp bad
  change ball E a s z = p at eqz
  subst p
  rcases h with base | ⟨w, hw⟩
  · have one := (Stages.cap_boundary E a s A meet z).mp base
    linarith
  exact (not_lt.mpr ((hit_ray z).mp ⟨w, (ball_emb E a s).injective hw⟩)) lo

end Poincare.Cylinder
