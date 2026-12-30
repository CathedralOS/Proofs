import QuotientSize
import Growth

noncomputable section
namespace Inequality.Ramification.Grid
open NumberField Module

variable (K : Type) [Field K] [NumberField K]

abbrev Coord := Fin (finrank ℤ (𝓞 K))
abbrev Points (k n : ℕ) := Fin k → Coord K → Fin n

def entry {n : ℕ} (x : Coord K → Fin n) : 𝓞 K :=
  (finBasis ℤ (𝓞 K)).equivFun.symm fun i => ((x i).val : ℤ)

theorem injective {n : ℕ} : Function.Injective (entry K (n := n)) := by
  intro x y h
  have eq := (finBasis ℤ (𝓞 K)).equivFun.symm.injective h
  funext i
  exact Fin.ext (Int.ofNat_injective (congrFun eq i))

theorem size (k n : ℕ) :
    Nat.card (Points K k n) = n ^ (finrank ℚ K * k) := by
  unfold Points Coord
  rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin, Nat.card_fin,
    RingOfIntegers.rank, pow_mul]

/-- A single constant bounds all sides of the coefficient grid under
    all embeddings. It depends only on the chosen integral basis. -/
theorem height :
    ∃ c : ℝ, ∀ (n : ℕ) (x : Coord K → Fin n) (σ : K →+* ℂ),
      ‖σ (entry K x).val‖ ≤ c * n := by
  classical
  let b := finBasis ℤ (𝓞 K)
  let _ := Fintype.ofFinite (K →+* ℂ)
  let weight (i : Coord K) := ∑ τ : K →+* ℂ, ‖τ (b i).val‖
  refine ⟨∑ i, weight i, ?_⟩
  intro n x σ
  let φ := σ.comp (algebraMap (𝓞 K) K)
  change ‖φ (b.equivFun.symm fun i => ((x i).val : ℤ))‖ ≤ _
  rw [Basis.equivFun_symm_apply, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_zsmul, zsmul_eq_mul, Int.cast_natCast, norm_mul, Complex.norm_natCast, mul_comm]
  refine mul_le_mul ?_ (Nat.cast_le.mpr (x i).isLt.le) (by positivity) ?_
  · exact Finset.single_le_sum (f := fun τ : K →+* ℂ => ‖τ (b i).val‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
  · exact Finset.sum_nonneg fun _ _ => norm_nonneg _

end Inequality.Ramification.Grid
end
