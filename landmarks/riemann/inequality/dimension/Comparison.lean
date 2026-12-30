
noncomputable section
namespace Inequality
open Real Module

theorem Divisibility.fullIndex {s t : ℕ} {W : System s t} {e : ℝ}
    (d : Divisibility.Data W e) (g : W.G) {I : Type} [Fintype I] (y : I → Vec t)
    (hy : ∀ i, y i ∈ W.maps g '' W.integral) : W.places.Index y (d.full * e) := by
  rw [d.model]
  refine ⟨fun l => d.full * d.rates.error l, fun l => mul_nonneg (by positivity)
    (d.rates.nonnegative l), ?_, fun i => ?_⟩
  · intro U primes
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (d.budget U primes) (by positivity)
  · intro _ _
    exact (d.chain i).matrix d.normalized g y hy

namespace Covolume
inductive Matched {s t : ℕ} (W : System s t) (b x r loss unit : ℝ) : Prop where
  | intro [Group W.G] [Fintype W.G] {S T I : Type} [Fintype I] [Nonempty I]
      [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
      [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
      (data : Isometry.Data W b S T I)
      (short : Submodule.span ℂ (W.short r loss) = ⊤)
      (divisibility : Divisibility.Data W unit)
      (compatible : divisibility.full ≤ finrank ℂ S)
      (bounds : Bounds divisibility b x loss)

theorem comparison10 {s t : ℕ} {W : System s t} {L e r x : ℝ}
    (hl : 45 ≤ L) (hb : 2 * exp L ≤ e)
    (room : 4 * (2 * x ^ 2 + (exp L)⁻¹) ≤ exp L) (data : Matched W (exp L) x r (L * e) e) :
    r ≤ 10 * (L * e) := by
  have big : 46 ≤ exp L := by linarith [add_one_le_exp L]
  have he : 0 ≤ e := by linarith
  have pl : 0 ≤ L := by linarith
  cases data with
  | intro action short d compatible bounds =>
    have witness := (action.localData (by linarith)).witness (by linarith)
    obtain ⟨ht, u, card, many⟩ := Spread.fullCount hl witness
    refine compareFamily (price := 4 * (2 * L - 1 / 2) * e) hl (mul_nonneg pl he) ht (completion_cost (exp_pos L) room) short bounds u many
      (Divisibility.fullIndex d)
      ?_ (by positivity) (by rw [← two_mul (L * e)]; exact budget10 hl hb)
    have price := Transported.joint_cost ℝ (· ≤ ·) (· * ·) 0 (fun _ _ _ => le_trans)
      (fun _ _ _ ha h => mul_le_mul_of_nonneg_left h ha)
      (fun _ _ _ => mul_le_mul_of_nonneg_right) (fun a b c => (mul_assoc a b c).symm.le)
      u.card d.full _ _ e (by positivity) he (Nat.cast_le.mpr compatible) card
    linarith only [price]

end Covolume
end Inequality
end
