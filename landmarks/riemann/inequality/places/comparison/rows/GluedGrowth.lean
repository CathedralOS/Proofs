import GluedRows
import HeckeSystem

noncomputable section
namespace Inequality.Adic.Comparison
open New Real Module Finset Ratios
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields} {t : ℕ} {u : Lift t}

def scale (D : @Data P fields) : ℝ := D.f * D.m * D.b * D.logB ^ 2

/-- The rank-one expansion of the comparison map, after repeating class rows by
    the index of their stabilizer, absorbs the factor aut into the pairing. -/
structure Frame (u : Lift t) (D : @Data P fields) where
  coords : Coordinates u.n
  split : Split u coords
  packets : ℕ
  fillings : ℕ
  aut : ℕ
  hook : ℕ
  glued : Fin packets × Fin fillings → Vec u.n
  expansion : ∀ y, u.compare y = ∑ i, coords.pair (glued i) y • glued i
  size : ∀ σ i, ‖coords.arch σ (glued i)‖ ^ 2 ≤ (aut : ℝ) * exp (2 * scale D) * (hook : ℝ)^2
  classes : ((packets : ℝ) * (exp D.b * (aut : ℝ)))^2 ≤ exp (scale D)
  columns : (fillings : ℝ) ≤ exp (D.x ^ 999)
  hooks : (hook : ℝ) ≤ exp (D.x ^ 999)

namespace Frame
variable (d : Frame u D)

theorem small (D : @Data P fields) (hl : 45 ≤ D.logB) : 3 * D.x ^ 999 ≤ D.b := by
  calc
    _ ≤ exp 2 * D.x ^ 999 := mul_le_mul_of_nonneg_right
      (by linarith only [Real.add_one_le_exp 2]) (by unfold Data.x; positivity)
    _ ≤ D.b := by
      unfold Data.x Data.b
      rw [← exp_nat_mul, ← exp_add, exp_le_exp]
      norm_num
      linarith only [hl, D.logX_le_logX₁, D.logX₁_le_logB]

theorem cost (hl : 45 ≤ D.logB) :
    ((d.packets : ℝ) * d.fillings) * ((d.aut : ℝ) * exp (2 * scale D) * (d.hook : ℝ)^2)
      ≤ exp (5 * scale D / 2) := by
  have root : (d.packets : ℝ) * (exp D.b * d.aut) ≤ exp (scale D / 2) := by
    refine le_of_sq_le_sq ?_ (exp_pos _).le
    rw [← exp_nat_mul, Nat.cast_two, mul_div_cancel₀ _ two_ne_zero]
    exact d.classes
  have allowance : (d.fillings : ℝ) * (d.hook : ℝ)^2 ≤ exp D.b := by
    calc
      _ ≤ exp (D.x ^ 999) * exp (D.x ^ 999) ^ 2 := by gcongr; exact d.columns; exact d.hooks
      _ ≤ exp D.b := by
        rw [← exp_nat_mul (D.x ^ 999) 2, ← exp_add, exp_le_exp, Nat.cast_two]
        linarith only [small D hl]
  calc
    _ = d.packets * ((d.fillings * (d.hook : ℝ)^2) * d.aut) * exp (2 * scale D) := by ring
    _ ≤ d.packets * (exp D.b * d.aut) * exp (2 * scale D) := by gcongr
    _ ≤ exp (scale D / 2) * exp (2 * scale D) := by gcongr
    _ = exp (5 * scale D / 2) := by rw [← exp_add]; congr 1; ring

theorem line (σ : ℂ ≃+* ℂ) (y : Vec u.n) (i : Fin d.packets × Fin d.fillings) :
    ‖d.coords.arch σ (d.coords.pair (d.glued i) y • d.glued i)‖ ≤
    ((d.aut : ℝ) * exp (2 * scale D) * (d.hook : ℝ)^2) * ‖d.coords.arch σ y‖ := by
  rw [Coordinates.arch_smul, norm_smul, Coordinates.transport]
  let τ := Coordinates.opposite σ
  calc
    _ ≤ (‖d.coords.arch τ (d.glued i)‖ * ‖d.coords.arch σ y‖) *
        ‖d.coords.arch σ (d.glued i)‖ :=
      mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
    _ = (‖d.coords.arch τ (d.glued i)‖ * ‖d.coords.arch σ (d.glued i)‖) *
        ‖d.coords.arch σ y‖ := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith only [sq_nonneg (‖d.coords.arch τ (d.glued i)‖ -
        ‖d.coords.arch σ (d.glued i)‖), d.size τ i, d.size σ i]

theorem short (hl : 45 ≤ D.logB) (σ : ℂ ≃+* ℂ) (y : Vec u.n) :
    ‖d.coords.arch σ (u.compare y)‖ ≤ exp (5 * scale D / 2) * ‖d.coords.arch σ y‖ := by
  let read : Vec u.n →+ EuclideanSpace ℂ (Fin d.coords.size) :=
    { toFun := d.coords.arch σ
      map_zero' := d.coords.arch_zero σ
      map_add' := d.coords.arch_add σ }
  change ‖read (u.compare y)‖ ≤ _
  rw [d.expansion, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => d.line σ y i)).trans ?_)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_mul, ← mul_assoc]
  simpa only [← mul_assoc] using mul_le_mul_of_nonneg_right (d.cost hl) (norm_nonneg (d.coords.arch σ y))

def energyAt (hl : 45 ≤ D.logB) (σ : ℂ ≃+* ℂ) {rate : ℝ}
    (bound : 5 * scale D / 2 ≤ rate) : u.Energy σ rate where
  sq y := ‖d.coords.arch σ y‖ ^ 2
  positive z hz := by
    apply pow_pos
    apply norm_pos_iff.mpr
    intro eq
    apply hz
    apply u.injective
    rw [map_zero]
    exact d.coords.arch_inj σ (eq.trans (d.coords.arch_zero σ).symm)
  scale α z := by rw [Coordinates.arch_smul, norm_smul, mul_pow]
  contract := d.split.contract σ
  short z := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (d.short hl σ _).trans (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr bound) (norm_nonneg _))

def energy (hl : 45 ≤ D.logB) (σ : ℂ ≃+* ℂ) : u.Energy σ (growth D) :=
  d.energyAt hl σ (by
    have hp : 0 ≤ scale D := by unfold scale Data.b; positivity
    change 5 * scale D / 2 ≤ 3 * scale D
    linarith)

include d in
theorem det (hl : 45 ≤ D.logB) (σ : ℂ ≃+* ℂ) :
    ‖σ u.compress.det‖ ≤ exp (t * (5 * scale D / 2)) :=
  u.infinite (d.energyAt hl σ le_rfl)

end Frame
end Inequality.Adic.Comparison
end
