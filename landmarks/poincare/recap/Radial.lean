import Remainder

namespace Poincare.Recap
open DifferentialGeometry.Topology Set
open scoped unitInterval

abbrev Ball := ClosedCell 3

def inside : Set Ball := {z | ‖z.val‖ < 1}
def outside : Set Ball := {z | 1 / 2 < ‖z.val‖}

theorem simple_inside : IsSimplyConnected inside := by
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  have eq : (Subtype.val : Ball → Model) '' inside = Metric.ball 0 1 := by
    ext x
    rw [Metric.mem_ball, dist_zero_right]
    exact ⟨by rintro ⟨z, hz, rfl⟩; exact hz, fun h => ⟨⟨x, h.le⟩, h, rfl⟩⟩
  rw [eq]
  let : ContractibleSpace (Metric.ball (0 : Model) 1) :=
    (convex_ball _ _).contractibleSpace ⟨0, by simp⟩
  exact SimplyConnectedSpace.ofContractible _

theorem simple_annulus : IsSimplyConnected (outside ∩ inside) := by
  let i : Ball → Model := fun z => (2 : ℝ) • z.val
  have emb : Topology.IsEmbedding i :=
    (Homeomorph.smulOfNeZero (2 : ℝ) (by norm_num)).isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have eq : i '' (outside ∩ inside) = Neck.shell := by
    ext x
    constructor
    · rintro ⟨z, ⟨lo, hi⟩, rfl⟩
      change 1 / 2 < ‖z.val‖ at lo
      change ‖z.val‖ < 1 at hi
      change 1 < ‖(2 : ℝ) • z.val‖ ∧ ‖(2 : ℝ) • z.val‖ < 2
      rw [norm_smul]
      norm_num
      constructor <;> linarith
    · rintro ⟨lo, hi⟩
      have half : ‖(2 : ℝ)⁻¹ • x‖ = 2⁻¹ * ‖x‖ := by rw [norm_smul]; norm_num
      have lt : ‖(2 : ℝ)⁻¹ • x‖ < 1 := by linarith
      exact ⟨⟨_, lt.le⟩, ⟨show 1 / 2 < ‖(2 : ℝ)⁻¹ • x‖ by linarith, lt⟩,
        smul_inv_smul₀ (by norm_num : (2 : ℝ) ≠ 0) x⟩
  rw [← emb.isSimplyConnected_image, eq]
  let : ContractibleSpace (Ioo (1 : ℝ) 2) :=
    (convex_Ioo _ _).contractibleSpace ⟨3 / 2, by constructor <;> norm_num⟩
  exact Neck.polar.toHomotopyEquiv.simplyConnectedSpace (hY := Neck.band)

-- The lower cutoff makes the homotopy continuous even at the center.
noncomputable def radius (z : Ball) := max (1 / 2 : ℝ) ‖z.val‖
noncomputable def factor (z : Ball) (t : I) := 1 - t.val + t.val / radius z

theorem pos (z : Ball) : 0 < radius z :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)

theorem scale_bounds (z : Ball) (t : I) :
    ‖z.val‖ ≤ ‖factor z t • z.val‖ ∧ ‖factor z t • z.val‖ ≤ 1 := by
  have up : radius z ≤ 1 := max_le (by norm_num) z.property
  have lo : 1 ≤ factor z t := by
    have h : t.val ≤ t.val / radius z :=
      (le_div_iff₀ (pos z)).mpr (mul_le_of_le_one_right t.property.1 up)
    unfold factor
    linarith
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le lo)]
  refine ⟨le_mul_of_one_le_left (norm_nonneg _) lo,
    (mul_le_mul_of_nonneg_left (le_max_right (1 / 2 : ℝ) _) (zero_le_one.trans lo)).trans ?_⟩
  change factor z t * radius z ≤ 1
  rw [factor, add_mul, div_mul_cancel₀ _ (pos z).ne']
  nlinarith [t.property.2]

noncomputable def expand (z : Ball) (t : I) : Ball :=
  ⟨factor z t • z.val, (scale_bounds z t).2⟩

theorem continuous_expand : Continuous (fun p : Ball × I => expand p.1 p.2) := by
  have hr : Continuous (radius ∘ (Prod.fst : Ball × I → Ball)) := by
    unfold radius
    fun_prop
  have h := (continuous_subtype_val.comp (continuous_snd (X := Ball) (Y := I))).div hr
    (fun p => (pos p.1).ne')
  exact (((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).add h).smul
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _

theorem expand_zero (z : Ball) : expand z 0 = z := by
  exact Subtype.ext (by simp [expand, factor])

theorem fixed (z : Ball) (h : ‖z.val‖ = 1) (t : I) : expand z t = z := by
  have eq : radius z = 1 := by rw [radius, h, max_eq_right (by norm_num)]
  exact Subtype.ext (by simp [expand, factor, eq])

theorem expand_one (z : Ball) (h : z ∈ outside) : ‖(expand z 1).val‖ = 1 := by
  have r : radius z = ‖z.val‖ := max_eq_right (le_of_lt h)
  have positive := pos z
  rw [r] at positive
  simp [expand, factor, r, norm_smul, positive.ne']

end Poincare.Recap
