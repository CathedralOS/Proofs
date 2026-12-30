import FrameBudget
import HeckeRealization

noncomputable section
namespace Inequality.Adic.Metrics.Tower
open New Real Finset Ratios Comparison

variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
  {s t : ℕ} {W : System s t} {u : Tower t} {a : Auxiliary u}

/-- Supply rows and exchanges before estimating any operator. -/
structure Frames (D : @Data P fields) (W : System s t) (u : Tower t) (a : Auxiliary u) where
  small : ∀ x ∈ a.vectors, ∀ σ, u.energy x σ ≤ exp (2 * D.x₁ ^ 2 * D.b ^ 2)
  turn : Chain (u.pairing a) (turns D.m) (5 * D.r) D.x₁
  factor : ∀ ξ, (‖a.γ ξ‖ : ℂ) = turn.scalar ξ
  chain : Chain (u.pairing a) (quotients D.m) (5 * D.r) D.x₁
  direction : ℝ
  main : W.main = D.m * remaining D * direction
  stages : ∀ j ∈ Icc 1 D.m, Σ det, GluedOperators D (u.pairing a) u.base det direction

namespace Frames
variable (d : Frames D W u a)

/-- Interface to callers which still use the older height budget. -/
def inputs (hl : 45 ≤ D.logB) : Inputs D W u a where
  small := d.small
  turn := d.turn
  factor := d.factor
  chain := d.chain
  direction := d.direction
  main := d.main
  stages j hj := ⟨(d.stages j hj).1, (d.stages j hj).2.operators hl⟩

/-- Keep the improved rate at each determinant, before forming the product. -/
def lifts (hl : 45 ≤ D.logB)
    (volume : Rallis u D.m (d.inputs hl).single d.chain.scalar) :
    Lifts (u.system W) (u.pairing a) D.m (5 * D.r) D.x₁ (frameLoss D) where
  base := u.base
  det j ξ := ((d.inputs hl).single j ξ).det
  chain := d.chain
  factor ξ := by rw [u.metric]; exact volume.volume ξ
  single j hj := by
    have eq : (fun ξ : u.Twist => ((d.inputs hl).single j ξ).det) = (d.stages j hj).1 := by
      funext ξ
      rw [Inputs.single, dite_eq_left hj]
      exact ((d.stages j hj).2.gram ξ).symm
    have h := (d.stages j hj).2.height hl
    rw [← eq, ← d.main] at h
    exact h

theorem cost (hl : 45 ≤ D.logB) :
    frameLoss D ≤ (5 + 12 / 10 ^ 8) * (D.f * D.a * D.logB ^ 3) := by
  have loglog : 1 ≤ log D.logB := by
    rw [le_log_iff_exp_le (by linarith)]
    exact exp_one_lt_d9.le.trans (by linarith)
  have hL : 10 ^ 8 ≤ D.logB := by
    linarith [D.mul_log_logB_le_logX, D.logX_le_logX₁, D.logX₁_le_logB]
  have hpos : 0 < D.logB := by linarith
  have inv := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 10 ^ 8) hL
  unfold frameLoss
  linarith only [mul_le_mul_of_nonneg_right inv
    (show 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3 by positivity),
    mul_le_mul_of_nonneg_right hL (show 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 2 by positivity)]

include d in
theorem volume_height (hl : 45 ≤ D.logB)
    (volume : Rallis u D.m (d.inputs hl).single d.chain.scalar) :
    valuations.Height (fun v => (u.eval u.base).form.det /
        (u.eval ((u.pairing a).choose v)).form.det)
      (t * (D.b / 4 + (5 + 12 / 10 ^ 8) * (D.f * D.a * D.logB ^ 3) - W.main)) := by
  have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
  have hv := (d.lifts hl volume).volume hm.ne' (exp_pos _).le (Ratios.budget D hl)
  rw [u.metric] at hv
  apply increase hv
  have main : (u.system W).main = W.main := rfl
  rw [main]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (add_le_add le_rfl (cost hl)) le_rfl) (Nat.cast_nonneg _)

end Frames
end Inequality.Adic.Metrics.Tower
end
