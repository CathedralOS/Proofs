import RestrictedBasis
import StableLattice
import EvaluationNorm

noncomputable section
namespace Inequality.Ramification.Contrast
open Module Finset
open scoped Classical
open New Residues
variable {P : Parameters} {fields : Construction.Fields} {D : @Data P fields}
    (K : Fin D.f → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {X S : Type} [Fintype X] [MulAction (UnitsAt K) X]
    [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (a : Scalars (UnitsAt K) X S)

abbrev Rank := finrank ℂ (space K a.translate)

def basis : Basis (Index K a) ℂ (Vec (Rank K a)) :=
  Basis.ofEquivFun ((finBasis ℂ (space K a.translate)).equivFun.symm.trans (restricted K a))

theorem column_eq (p : Index K a) :
    full a (restriction K a.translate (basis K a p)) = column p := by
  let e := (finBasis ℂ (space K a.translate)).equivFun
  have image : (restricted K a) (vector K a p) = Pi.single p 1 := by
    funext q
    change coordinates K a _ _ = _
    rw [entry, Pi.single_apply]
  have repr : basis K a p = e (vector K a p) := by
    simp only [basis, Basis.coe_ofEquivFun]
    rw [← image, LinearEquiv.symm_trans_apply,
      LinearEquiv.symm_apply_apply]
    rfl
  rw [repr]
  change full a (e.symm (e (vector K a p))).val = _
  rw [LinearEquiv.symm_apply_apply]
  exact (full a).apply_symm_apply _

theorem inside (p : Index K a) :
    restriction K a.translate (basis K a p) ∈ lattice a := by
  intro q
  obtain ⟨m, hm⟩ := integral p q
  exact ⟨m, 0, by simp [column_eq, hm]⟩

theorem size (p : Index K a) (σ : ℂ ≃+* ℂ) :
    ‖measure a σ (restriction K a.translate (basis K a p))‖ ^ 2 = 2 ^ D.f := by
  rw [measure_sq, column_eq]
  simp only [fixed, norm_sq, Fintype.card_fin]

theorem bound (hl : 45 ≤ D.logB) :
    (4 : ℝ) ^ D.f ≤ Real.exp (D.f * D.a * D.logB ^ 3) := by
  have ha : (1 : ℝ) ≤ D.a := by
    have h : 0 < D.a := Nat.cast_pos.mp D.a_pos
    exact_mod_cast h
  have log : Real.log 4 ≤ (D.a : ℝ) * D.logB ^ 3 := by
    have le : (45 : ℝ) ^ 3 ≤ D.logB ^ 3 := pow_le_pow_left₀ (by norm_num) hl _
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  rw [← Real.exp_log (by norm_num : (0 : ℝ) < 4), ← Real.exp_nat_mul, Real.exp_le_exp,
    mul_assoc]
  exact mul_le_mul_of_nonneg_left log (Nat.cast_nonneg _)

end Inequality.Ramification.Contrast
end
