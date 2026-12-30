namespace Poincare.Atlas

theorem seam_positive {r gap det source target : ℝ}
    (hg : 0 < gap) (hr : 0 < r) (hs : 0 < source) (ht : target < 0)
    (frames : det * source = -(gap * r⁻¹) ^ 2 * target) : 0 < det :=
  Transported.seam_sign ℝ (· * ·) Inv.inv Neg.neg (0 < ·) (· < 0)
    (fun _ _ => mul_pos) (fun _ => inv_pos.mpr) (fun _ => neg_neg_of_pos)
    (fun _ _ => mul_pos_of_neg_of_neg) (fun _ _ hb => (mul_pos_iff_of_pos_right hb).mp)
    Eq (fun _ _ eq h => eq.symm ▸ h)
    gap r det source target hg hr hs ht (by simpa only [pow_two] using frames)

-- Keeping the target frame positive would give a negative determinant.
theorem same_orientation_fails :
    ¬ ∀ det : ℝ, det * 1 = -((1 : ℝ) * 1⁻¹) ^ 2 * 1 → 0 < det := by
  intro claim
  have bad := claim (-1) (by norm_num)
  norm_num at bad

end Poincare.Atlas
