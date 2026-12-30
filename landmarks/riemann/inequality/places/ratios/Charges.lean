import Products

noncomputable section
namespace Inequality.Adic.Ratios
open Finset Real New

theorem budget {P : Parameters} {fields : Construction.Fields} (D : @Data P fields) (large : 45 ≤ D.logB) :
    2 * ((D.m : ℝ) * D.m * ((↑(5 * D.r) : ℝ) * D.x₁)) ≤ D.b := by
  have coefficient : (120 : ℝ) ≤ exp 20 := by
    rw [show (20 : ℝ) = 10 + 10 by norm_num, exp_add]
    nlinarith [Real.add_one_le_exp 10]
  calc
    _ ≤ 2 * ((2 * exp (D.logX / 2)) * (2 * exp (D.logX / 2)) *
        (5 * (3 * exp (5 * D.logX)) * exp D.logX₁)) := by
      unfold Data.x₁
      push_cast
      gcongr
      · exact D.m_mem.2
      · exact D.m_mem.2
      · exact D.r_mem.2
    _ = 120 * exp (6 * D.logX + D.logX₁) := by
      rw [show 6 * D.logX = D.logX / 2 + D.logX / 2 + 5 * D.logX by ring]
      simp only [exp_add]
      ring
    _ ≤ exp 20 * exp (6 * D.logX + D.logX₁) := by gcongr
    _ ≤ D.b := by
      rw [← exp_add, Data.b, exp_le_exp]
      linarith only [large, D.logX_le_logX₁, D.logX₁_le_logB]

def turns (m : ℕ) := range m ×ˢ range m

def quotients (m : ℕ) := ((Ioc 0 m) ×ˢ (Ioc 0 m)).filter (fun ij => ij.1 < ij.2)

-- Pair each strict upper-triangular entry with its transpose. No diagonal
-- terms occur, so this gives a smaller bound than charging the whole square.
theorem count (m : ℕ) : 2 * (quotients m).card = m * m - m := by
  have split : (Ioc 0 m).offDiag = quotients m ∪ (quotients m).image Prod.swap := by
    ext ⟨i, j⟩
    simp [quotients, Finset.mem_offDiag, Prod.swap]
    omega
  have disjoint : Disjoint (quotients m) ((quotients m).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ij h h'
    obtain ⟨kl, hk, rfl⟩ := Finset.mem_image.mp h'
    exact (Finset.mem_filter.mp h).2.not_ge (Finset.mem_filter.mp hk).2.le
  have h := Finset.offDiag_card (Ioc 0 m)
  rw [split, card_union_of_disjoint disjoint, card_image_of_injective _ Prod.swap_injective,
    Nat.card_Ioc, Nat.sub_zero, ← two_mul] at h
  exact h

variable {m width : ℕ} {b x : ℝ} {t : ℕ} {f : Family t} {a : Pairing f}

theorem turnCharge (c : Chain a (turns m) width x) (hx : 0 ≤ x)
    (room : 2 * ((m : ℝ) * m * (width * x)) ≤ b)
    (factor : ∀ ξ, (‖a.γ ξ‖ : ℂ) = c.scalar ξ) :
    valuations.Height (fun v => (Star.star (a.γ (a.choose v)) * a.γ (a.choose v))⁻¹) b := by
  have h := valuations.power (c.height hx) 2
  rw [show (turns m).card = m * m by simp [turns], Nat.cast_mul, Nat.cast_ofNat] at h
  convert increase h room using 1
  funext v
  rw [Pi.pow_apply, inv_pow, ← factor]
  exact congrArg Inv.inv (Complex.conj_mul' _)

theorem quotientCharge (c : Chain a (quotients m) width x) (hx : 0 ≤ x)
    (room : 2 * ((m : ℝ) * m * (width * x)) ≤ b) :
    valuations.Height (fun v => (c.scalar (a.choose v))⁻¹) (b / 4) := by
  have h : (2 : ℝ) * (quotients m).card ≤ (m : ℝ) * m := by
    exact_mod_cast (count m).trans_le (Nat.sub_le _ _)
  apply increase (c.height hx)
  linarith only [room, mul_le_mul_of_nonneg_right h (show 0 ≤ (width : ℝ) * x by positivity)]

end Inequality.Adic.Ratios
end
