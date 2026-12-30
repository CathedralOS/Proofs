import Adaptive
import SelectedPlaces

noncomputable section
namespace Inequality.Adaptive
open New Real Module Finset Adic Adic.Ratios Threshold

variable {s t : ℕ} {W : System s t} {f : Family t} {P : Parameters}
  {fields : Construction.Fields} {D : @Data P fields}

/-- Use the original family for Hecke heights and only the two selected
    twists for local colength. The maps, lift and metric do not change. -/
theorem selectedCost (system : Hecke.SystemData D W f) (hl : 45 ≤ D.logB)
    [Group ((f.selected system.choose).system W).G]
    [Fintype ((f.selected system.choose).system W).G]
    {S T I E : Type} [Fintype I] [Nonempty I] [NormedAddCommGroup E]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    (action : Isometry.Data ((f.selected system.choose).system W) D.b S T I)
    (d : Source W (f.selected system.choose) (D.f * D.a * D.logB ^ 3))
    (full : d.full = finrank ℂ S)
    (primes : ∀ l ∈ d.rates.support, (l : ℝ) < D.x₁ ∨ l = D.N)
    (vectors : Short.Source W.integral action.cut E (D.f * D.a * D.logB ^ 3))
    (estimates : Short.Estimates d vectors (D.m * D.totalRemainder) D.x) :
    D.m * D.totalRemainder ≤ coefficient * (D.f * D.a * D.logB ^ 4) := by
  refine le_trans (b := (4 * precision D + 23) * (D.f * D.a * D.logB ^ 3)) ?_ ?_
  swap
  · have hL : 0 < D.logB := by linarith
    exact (mul_le_mul_of_nonneg_right (rounding D hl)
      (by positivity : 0 ≤ (D.f : ℝ) * D.a * D.logB ^ 3)).trans_eq (by ring)
  have big : 46 ≤ D.b := by linarith [show D.logB + 1 ≤ D.b from add_one_le_exp _]
  have hp := Threshold.large D hl
  let e := D.f * D.a * D.logB ^ 3
  have hb : 2 * D.b ≤ e := Projection.twoUnits fields D hl
  have he : 0 ≤ e := by linarith
  have pp : 0 ≤ precision D := by linarith
  have hm : 0 < (D.m : ℝ) := (exp_pos _).trans_le D.m_mem.1
  let bounds := (tight system hl).estimates hm.ne' (exp_pos _).le (Ratios.budget D hl)
  have short := Short.Estimates.spanning (d := d) (a := vectors) D hl action.injective primes
    estimates (Short.five D hl)
  have witness := (action.localData (by linarith)).witness (by linarith)
  obtain ⟨ht, u, card, many⟩ := Adaptive.family (by linarith : 2 ≤ D.b)
    (by linarith : 45 ≤ precision D) (space D hl) witness
  have cost := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
    (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
    (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
    u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr full.le) card
  refine Covolume.compareFamily (W := (f.selected system.choose).system W) (L := precision D) (by linarith)
    (show 0 ≤ 5 * e by positivity) ht (completion D hl) short (bounds.selectedBounds d) u many
    (Divisibility.fullIndex d.data) ?_ (by positivity) (payment hl hb)
  change 2 * (u.card * (d.full * e)) ≤ _
  linarith only [cost]

end Inequality.Adaptive
end
