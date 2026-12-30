import Orbit

noncomputable section
namespace Inequality.Ramification
open Module LinearMap Short

variable {S : Type} [AddCommGroup S] [Module ℂ S]

def cycleSum (r : ℕ) (A : End ℂ S) : End ℂ S := ∑ i ∈ Finset.range r, A ^ i

/-- Discrete integration with a correction for the constant term. -/
def primitive (r : ℕ) (A : End ℂ S) : End ℂ S :=
  (r : ℂ)⁻¹ • ∑ i ∈ Finset.range r, cycleSum i A

theorem integrate {r : ℕ} [NeZero r] (A : End ℂ S) {x : S} (h : cycleSum r A x = 0) :
    (1 - A) (primitive r A x) = x := by
  have expand : (1 - A) * (∑ i ∈ Finset.range r, cycleSum i A) =
      r • (1 : End ℂ S) - cycleSum r A := by
    rw [Finset.mul_sum]
    simp only [cycleSum, mul_neg_geom_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
  have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne r)
  change ((1 - A) * primitive r A) x = x
  rw [primitive, mul_smul_comm, expand, LinearMap.smul_apply, LinearMap.sub_apply, h, sub_zero,
    ← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply, one_apply_eq_self, inv_smul_smul₀ hr]

private theorem commutes {A : End ℂ S} {rest : List (End ℂ S)}
    (h : ∀ B ∈ rest, Commute A B) : Commute A (differences rest) := by
  apply Commute.list_prod_right
  intro C hc
  obtain ⟨B, hb, rfl⟩ := List.mem_map.mp hc
  exact (Commute.one_right A).sub_right (h B hb)

private theorem primitiveCommutes {A B : End ℂ S} (h : Commute B A) (r : ℕ) :
    Commute B (primitive r A) := by
  apply Commute.smul_right
  apply Commute.sum_right
  intro i _
  exact Commute.sum_right _ _ _ fun j _ => h.pow_right j

theorem image {r : ℕ} [NeZero r] (actions : List (End ℂ S))
    (comm : ∀ A ∈ actions, ∀ B ∈ actions, Commute A B)
    (periodic : ∀ A ∈ actions, A ^ r = 1) (x : S) :
    x ∈ range (differences actions) ↔ ∀ A ∈ actions, cycleSum r A x = 0 := by
  induction actions with
  | nil => simp [differences]
  | cons A rest ih =>
    have next {B} (hb : B ∈ rest) := List.mem_cons_of_mem A hb
    have commute := commutes (A := A) (rest := rest) fun B hb =>
      comm A (by simp) B (next hb)
    specialize ih (fun B hb C hc => comm B (next hb) C (next hc))
      (fun B hb => periodic B (next hb))
    rw [show differences (A :: rest) = (1 - A) * differences rest by simp [differences],
      List.forall_mem_cons, ← ih]
    constructor
    · rintro ⟨y, rfl⟩
      constructor
      · have cancel : cycleSum r A * (1 - A) = 0 := by
          rw [cycleSum, geom_sum_mul_neg, periodic A (by simp), sub_self]
        change (cycleSum r A * ((1 - A) * differences rest)) y = 0
        rw [← mul_assoc, cancel, zero_mul, LinearMap.zero_apply]
      · rw [((Commute.one_left _).sub_left commute).eq]
        exact ⟨(1 - A) y, rfl⟩
    · rintro ⟨zero, y, prior⟩
      refine ⟨primitive r A y, ?_⟩
      exact Transported.joint_preimage S Eq (1 - A : End ℂ S) (differences rest) (primitive r A)
        (fun _ _ _ => Eq.trans) (fun f _ _ => congrArg f)
        (fun v => DFunLike.congr_fun (primitiveCommutes commute.symm r).eq v)
        x y (integrate A zero) prior

end Inequality.Ramification
end
